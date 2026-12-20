/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.MatrixLocus
import TasepSchubert.Attr
import TasepSchubert.Proof.Birational.Intersections
import TasepSchubert.Proof.Tower.Fiber
import TasepSchubert.Proof.Tower.Indices
import TasepSchubert.Proof.Tower.PointStep
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Order.Fin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Flags with small intersections with the ambient bounds

Make the choices in the flag tower successively, avoiding the finitely many proper
subspaces that could increase an intersection unnecessarily. This gives the simultaneous
bound on the excess dimensions used in Proposition 5.1.
-/

public section

namespace TasepSchubert.Birational

open Module Submodule Tower MatrixLocus

/-- The ambient bound at one step of a flag. -/
@[expose] noncomputable def flagBound {n M s : ℕ} {b : Fin s → ℕ}
    {lam : Fin s → Fin (s + 1)}
    (W : TowerFlag n M b lam) (i : Fin s) : Submodule ℂ (ShiftSpace n M) :=
  towerBound (b i) (W.space (lam i))

/-- Nesting of the prescribed bounds follows from nesting of the coordinate and tower flags. -/
theorem flagBound_mono {n M s : ℕ} {b : Fin s → ℕ} {lam : Fin s → Fin (s + 1)}
    (hb : Monotone b) (hl : Monotone lam) (W : TowerFlag n M b lam) :
    Monotone (flagBound W) := by
  intro i j hij
  refine sup_le_sup ?_ (map_mono (W.mono (hl hij)))
  intro v hv
  exact Pi.mem_spanSubset_iff.mpr fun x hx ↦
    Pi.mem_spanSubset_iff.mp hv x fun h ↦ hx ⟨h.1, h.2.trans_le (Nat.succ_le_succ (hb hij))⟩

/-- The bound at a prefix index uses the same earlier subspace in the extended flag. -/
private theorem prefixLambda_castSucc' {s : ℕ} {lam : Fin (s + 1) → Fin (s + 2)}
    {hlam : ∀ i, (lam i).val ≤ i.val} (i : Fin s) :
    (prefixLambda lam hlam i).castSucc = lam i.castSucc := Fin.ext rfl

/-- Append a top subspace obeying the prescribed bound. -/
private def appendSpace {n M s : ℕ} {b : Fin (s + 1) → ℕ} {lam : Fin (s + 1) → Fin (s + 2)}
    {hlam : ∀ i, (lam i).val ≤ i.val}
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam))
    (U : Submodule ℂ (ShiftSpace n M)) (hW : W.space (Fin.last s) ≤ U)
    (hU : U ≤ nextBound W) (hr : finrank ℂ U = s + 1) : TowerFlag n M b lam where
  space := Fin.lastCases U W.space
  zero := by
    rw [show (0 : Fin (s + 2)) = (0 : Fin (s + 1)).castSucc by ext; simp,
      Fin.lastCases_castSucc, W.zero]
  mono := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases (fun _ => le_rfl) (fun i _ => ?_) i
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using
        (W.mono (Fin.le_last i)).trans hW
    · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
      · exact (not_le_of_gt (Fin.castSucc_lt_last j) h).elim
      · simpa only [Fin.lastCases_castSucc] using W.mono (show i ≤ j from h)
  dim := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.lastCases_last]
      exact hr
    · rw [Fin.lastCases_castSucc]
      exact W.dim j
  le_bound := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [show (Fin.last s).succ = Fin.last (s + 1) from rfl, Fin.lastCases_last,
        ← show (lastLambda lam hlam).castSucc = lam (Fin.last s) from Fin.ext rfl,
        Fin.lastCases_castSucc]
      exact hU
    · rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl,
        ← prefixLambda_castSucc' (hlam := hlam) i, Fin.lastCases_castSucc,
        Fin.lastCases_castSucc]
      exact W.le_bound i

/-- The complex-point flag obtained by generic successive choices has the expected
ambient dimensions and obeys `dim (W_l ∩ B_j) ≤ j + d_l - d_j` for `j ≤ l`. -/
private theorem exists_flag_aux {n M s : ℕ} (hs : s ≤ M) (b d : Fin s → ℕ)
    (lam : Fin s → Fin (s + 1)) (hb : Monotone b) (hd : Monotone d) (hl : Monotone lam)
    (hwidth : ∀ i, b i < n - 1) (hdb : ∀ i, d i ≤ b i)
    (hdi : ∀ i, d i + (lam i).val = i.val) :
    ∃ W : TowerFlag n M b lam,
      (∀ j, finrank ℂ (flagBound W j) = j.val + 1 + (b j - d j)) ∧
      ∀ j l : Fin s, j ≤ l →
        finrank ℂ (W.space l.succ ⊓ flagBound W j : Submodule ℂ (ShiftSpace n M)) ≤
          j.val + 1 + (d l - d j) := by
  induction s with
  | zero =>
    let W : TowerFlag n M b lam :=
      { space := fun _ ↦ ⊥
        zero := rfl
        mono := fun _ _ _ ↦ le_rfl
        dim := Fin.cases (by simp) (fun i ↦ i.elim0)
        le_bound := fun i ↦ i.elim0 }
    exact ⟨W, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ s ih =>
    let L := Fin.last s
    have hlam (i : Fin (s + 1)) : (lam i).val ≤ i.val := by have := hdi i; omega
    obtain ⟨W, hdim, hint⟩ := ih (by omega) (b ∘ Fin.castSucc) (d ∘ Fin.castSucc)
      (prefixLambda lam hlam) (hb.comp Fin.strictMono_castSucc.monotone)
      (hd.comp Fin.strictMono_castSucc.monotone)
      (fun _ _ hij ↦ hl (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun i ↦ hwidth i.castSucc) (fun i ↦ hdb i.castSucc) (fun i ↦ hdi i.castSucc)
    let A := W.space (Fin.last s)
    let B := nextBound W
    have hAB : A ≤ B := previous_le_nextBound hlam hb hl W
    have hA : finrank ℂ A = s := W.dim _
    have hB : finrank ℂ B = s + 1 + (b L - d L) := by
      have h := nextQuotient_finrank hlam W hAB (by omega) (hwidth L)
      have he := (A.comap B.subtype).finrank_quotient_add_finrank
      rw [(comapSubtypeEquivOfLe hAB).finrank_eq, hA, h] at he
      have hL : d L + (lam L).val = s := hdi L
      have hdbL := hdb L
      change b L + 1 + (lam L).val - s + s = finrank ℂ B at he
      omega
    have hlt : A < B := lt_of_le_of_ne hAB (fun h ↦ by rw [h] at hA; omega)
    have hCB (i : Fin s) : flagBound W i ≤ B := by
      refine sup_le_sup ?_ (map_mono (W.mono ?_))
      · intro v hv
        exact Pi.mem_spanSubset_iff.mpr fun x hx ↦ Pi.mem_spanSubset_iff.mp hv x fun hh ↦
          hx ⟨hh.1, hh.2.trans_le (Nat.succ_le_succ (hb (Fin.le_last i.castSucc)))⟩
      · exact hl (Fin.le_last i.castSucc)
    let := CharZero.infinite ℂ
    obtain ⟨U, hAU, hUB, hU, hnew⟩ :=
      exists_extension_with_minimal_intersections hlt (flagBound W) hCB
    let W' := appendSpace W U hAU hUB (hU.trans (by rw [hA]))
    have hp (i : Fin (s + 1)) : W'.space i.castSucc = W.space i := by
      simp only [W', appendSpace, Fin.lastCases_castSucc]
    have htop : W'.space L.succ = U := by
      rw [show L.succ = Fin.last (s + 1) from rfl]
      simp only [W', appendSpace, Fin.lastCases_last]
    have hpB (i : Fin s) : flagBound W' i.castSucc = flagBound W i := by
      unfold flagBound
      rw [← prefixLambda_castSucc' (hlam := hlam) i, hp]
      rfl
    have htopB : flagBound W' L = B := by
      unfold flagBound
      rw [← show (lastLambda lam hlam).castSucc = lam L from Fin.ext rfl, hp]
    refine ⟨W', ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [htopB]; exact hB
      · rw [hpB]; exact hdim j
    · intro j l hjl
      refine Fin.lastCases ?_ (fun l hjl ↦ ?_) l hjl
      · intro _
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rw [htop, htopB, inf_eq_left.mpr hUB, hU, hA]
          simp
        · rw [htop, hpB, hnew, hdim, hA, hB, max_le_iff]
          have hdbj := hdb j.castSucc
          have hdbl := hdb L
          have hbj : b j.castSucc ≤ b L := hb (Fin.le_last j.castSucc)
          have hdj : d j.castSucc ≤ d L := hd (Fin.le_last j.castSucc)
          change finrank ℂ (A ⊓ flagBound W j : Submodule ℂ (ShiftSpace n M)) ≤
              j.val + 1 + (d L - d j.castSucc) ∧
            s + 1 + (j.val + 1 + (b j.castSucc - d j.castSucc)) - (s + 1 + (b L - d L)) ≤
              j.val + 1 + (d L - d j.castSucc)
          refine ⟨?_, by omega⟩
          have hj : j.val < s := j.isLt
          let p : Fin s := ⟨s - 1, by omega⟩
          have hp' : p.succ = Fin.last s := Fin.ext (by change s - 1 + 1 = s; omega)
          have hjp : j ≤ p := by change j.val ≤ s - 1; omega
          have hi := hint j p hjp
          rw [hp'] at hi
          have hdp : d p.castSucc ≤ d L := hd (Fin.le_last _)
          exact hi.trans (Nat.add_le_add_left (Nat.sub_le_sub_right hdp _) _)
      · refine Fin.lastCases (fun h ↦ (not_le_of_gt (Fin.castSucc_lt_last l) h).elim)
          (fun j h ↦ ?_) j hjl
        rw [show l.castSucc.succ = l.succ.castSucc from Fin.ext rfl, hp, hpB]
        exact hint j l (Fin.castSucc_le_castSucc_iff.mp h)

/-- There is one tower flag on which all the intersection bounds of Proposition 5.1 hold. -/
@[tasep_schubert "lem_birational_small_intersections"]
theorem exists_flag_with_small_intersections {n m : ℕ} (a : ExtractionData n m) (ha : a.Valid) :
    ∃ W : TowerFlag n m a.b (lambdaIndex a),
      (∀ j, finrank ℂ (flagBound W j) = j.val + 1 + (a.b j - a.d j)) ∧
      ∀ j l : Fin m, j ≤ l →
        finrank ℂ (W.space l.succ ⊓ flagBound W j : Submodule ℂ (ShiftSpace n m)) ≤
          j.val + 1 + (a.d l - a.d j) := by
  apply exists_flag_aux le_rfl a.b a.d (lambdaIndex a) ha.1 (incoming_monotone a ha.1)
    (fun _ _ h ↦ lambda_monotone a h) ha.2 (incoming_le_width a ha.1)
  intro i
  change a.d i + (i.val - a.d i) = i.val
  exact Nat.add_sub_of_le (incoming_le_index a i)

end TasepSchubert.Birational
