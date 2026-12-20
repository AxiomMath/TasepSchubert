/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Coefficient
public import TasepSchubert.Proof.SpectralStep
public import TasepSchubert.Proof.SpliceEmpty
import TasepSchubert.Proof.Encoding
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The full spectral coefficient formula

Induct along the canonical move code, transporting the coefficient expression by one legal
suffix rotation each time. Specialization gives the steady formula assuming only Cantini's
extension of stationary weights to the spectral system.
-/

public section

namespace TasepSchubert

namespace SpectralProof

/-- The formula for a list of recorded columns, avoiding dependence on its length in rewrites. -/
private noncomputable def listRhs {n : ℕ} (v : Equiv.Perm (Fin n)) (ms : List (Move n)) :=
  spectralRhs v (fun i : Fin ms.length => (ms.get i).r) (fun i => (ms.get i).h)

/-- Transport of the move-length index preserves the spectral expression. -/
private theorem spectralRhs_congr {m k n : ℕ} (v : Equiv.Perm (Fin n))
    (a : Fin m → ℕ) (b : Fin k → ℕ) (c : Fin m → Fin n) (d : Fin k → Fin n) (hm : m = k)
    (h : ∀ i j, i.val = j.val → a i = b j ∧ c i = d j) :
    spectralRhs v a c = spectralRhs v b d := by
  subst k
  rw [show a = b from funext fun i => (h i i rfl).1, show c = d from funext fun i => (h i i rfl).2]

/-- Appending one recorded move appends its entries separately to both parameter tuples. -/
private theorem listRhs_append {n : ℕ} (v : Equiv.Perm (Fin n)) (ms : List (Move n))
    (s : Move n) :
    listRhs v (ms ++ [s]) = spectralRhs v (snoc (fun j : Fin ms.length => (ms.get j).r) s.r)
      (snoc (fun j : Fin ms.length => (ms.get j).h) s.h) := by
  apply spectralRhs_congr _ _ _ _ _ (by simp)
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simp [snoc, List.get_eq_getElem, hij]
  · have hi : i.val = ms.length := hij
    simp [snoc, List.get_eq_getElem, hi]

/-- In the old canonical code there are no move types below a fixed prefix. -/
private theorem type_bounds {n r : ℕ} (v : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hv : FixesPrefix r v) (i : Fin (canonicalMoves v).length) :
    r ≤ ((canonicalMoves v).get i).r ∧ ((canonicalMoves v).get i).r < n := by
  have hmem := List.mem_map_of_mem (f := Move.r) ((canonicalMoves v).get_mem i)
  rw [canonicalMoves_map_r hn] at hmem
  simp only [canonicalMoveTypes, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_replicate] at hmem
  obtain ⟨k, hk, hpos, he⟩ := hmem
  rw [he]
  refine ⟨?_, by omega⟩
  by_contra! hlt
  exact hpos (hv.moveCount_eq_zero ⟨by omega, by omega⟩ hlt)

end SpectralProof

open SpectralProof in
/-- Proposition 3.3: spectral weights of words starting with one satisfy the residue formula. -/
theorem prop_full : ∀ {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩),
    let ms := canonicalMoves w
    (G w : SiteSeries n) = MvPowerSeries.C (eta w) *
      spectralRhs w (fun j : Fin ms.length ↦ (ms.get j).r) (fun j ↦ (ms.get j).h) := by
  intro n hn ψ hψ G hG w hw
  let E (v : Equiv.Perm (Fin n)) := (G v : SiteSeries n) =
    MvPowerSeries.C (eta v) * SpectralProof.listRhs v (canonicalMoves v)
  change E w
  apply canonicalMoves_induction (by omega) E (emptyFormula hn hψ hG) _ w
    ((fixesPrefix_one_iff (by omega) w).2 hw)
  intro v r hr hrn hv hlast ih
  let i : Fin n := ⟨r, by omega⟩
  let ms := canonicalMoves v
  let t (j : Fin ms.length) := (ms.get j).r
  let hs (j : Fin ms.length) := (ms.get j).h
  change (G (move r v) : SiteSeries n) =
    MvPowerSeries.C (eta (move r v)) * listRhs (move r v) (canonicalMoves (move r v))
  rw [canonicalMoves_move hr hrn hv hlast, listRhs_append]
  exact spectralSplice v t hs i hr hrn hv hlast (type_bounds v (by omega) hv) hG ih

/-- Proposition 3.1, conditional only on the existence of the normalized spectral extension. -/
theorem prop_formula_of_exchange (hex : CantiniExchange) : ∀ {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    (_hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩),
    let ms := canonicalMoves w
    let r : Fin ms.length → ℕ := fun j ↦ (ms.get j).r
    let b := residueBounds n r
    ∃ F : WeightPoly, ψ w = eta w * F ∧ F = formulaRhs n r ∧
      specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) :=
  prop_formula_of_full hex prop_full

end TasepSchubert
