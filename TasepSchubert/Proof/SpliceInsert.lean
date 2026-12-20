/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Definitions
public import TasepSchubert.Proof.Splice
public import TasepSchubert.Proof.SpliceFubini
public import TasepSchubert.Proof.SpliceLengths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.RingTheory.MvPowerSeries.Basic
import TasepSchubert.Defs.Moves

/-!
# Inserting the reflected column

The reversed polynomial gives exactly the extra factors of the next column of `D B`.
-/

public section

namespace TasepSchubert.SpectralProof

open scoped BigOperators

open Polynomial (C X)

/-- A linear factor with constant term one has degree at most one. -/
private theorem linearFactor_degree {A : Type*} [CommSemiring A] (a : A) :
    (1 + C a * X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le a 1

/-- Reflection at degree one interchanges the two coefficients of a linear factor. -/
private theorem linearFactor_reflect {A : Type*} [CommSemiring A] (a : A) :
    (1 + C a * X).reflect 1 = X + C a := by
  have h₀ := Polynomial.reflect_C_mul_X_pow (R := A) 1 0 (c := 1)
  have h₁ := Polynomial.reflect_C_mul_X_pow (R := A) 1 1 (c := a)
  rw [Polynomial.reflect_add]
  simp_all only [pow_zero, Polynomial.C_1, mul_one, one_mul, pow_one,
    Polynomial.revAt_le (Nat.zero_le 1), Polynomial.revAt_le (le_refl 1), Nat.sub_zero,
    Nat.sub_self]

/-- Reflect a product of linear factors using their number as the degree bound. -/
private theorem reflect_linearProduct {A ι : Type*} [CommSemiring A]
    (s : Finset ι) (a : ι → A) :
    (∏ i ∈ s, (1 + C (a i) * X)).natDegree ≤ s.card ∧
      (∏ i ∈ s, (1 + C (a i) * X)).reflect s.card = ∏ i ∈ s, (X + C (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Polynomial.natDegree_one, le_refl, true_and]
    simpa only [Polynomial.revAt_le (le_refl 0), Nat.sub_self, pow_zero, Polynomial.C_1, mul_one]
      using Polynomial.reflect_C_mul_X_pow (R := A) 0 0 (c := 1)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_comm s.card 1]
    refine ⟨Polynomial.natDegree_mul_le_of_le (linearFactor_degree _) ih.1, ?_⟩
    rw [Polynomial.reflect_mul _ _ (linearFactor_degree _) ih.1, linearFactor_reflect, ih.2]

/-- The reflected seed gives the particle factors and incoming differences of the last column. -/
private theorem seed_reflect {m n : ℕ} (t : Fin m → ℕ) (hd : (active n t).card ≤ n - 1) :
    (seed n t).natDegree ≤ n - 1 ∧
      (seed n t).reflect (n - 1) =
        (∏ p ∈ Finset.range (n - 1 - (active n t).card),
          (X + C (MvPolynomial.C (xVar (p + 1))))) *
          ∏ i ∈ active n t, (X - C (MvPolynomial.X i)) := by
  have hp := reflect_linearProduct (Finset.range (n - 1 - (active n t).card))
    (fun p => (MvPolynomial.C (xVar (p + 1)) : MovePolynomial m))
  have hs := reflect_linearProduct (active n t) (fun i => -(MvPolynomial.X i : MovePolynomial m))
  simp only [Finset.card_range] at hp
  simp only [map_neg, neg_mul, ← sub_eq_add_neg] at hs
  have hsum : n - 1 - (active n t).card + (active n t).card = n - 1 :=
    Nat.sub_add_cancel hd
  unfold seed P sprouts
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  constructor
  · exact (Polynomial.natDegree_mul_le_of_le hp.1 hs.1).trans_eq hsum
  · calc
      _ = Polynomial.reflect (_ + _) _ := congrArg (fun N => Polynomial.reflect N _) hsum.symm
      _ = _ := by rw [Polynomial.reflect_mul _ _ hp.1 hs.1, hp.2, hs.2]

/-- Appending a type leaves the widths of existing columns unchanged. -/
private theorem widths_snoc {m : ℕ} (n : ℕ) (t : Fin m → ℕ) (r : ℕ) :
    residueBounds n (snoc t r) = snoc (residueBounds n t) (n - 1 - r) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [residueBounds, ExtractionData.ofTypes]
  · simp [residueBounds, ExtractionData.ofTypes]

/-- The incoming sets in existing columns are precisely their old sets, with renamed indices. -/
private theorem incoming_snoc_castSucc {m : ℕ}
    (n : ℕ) (t : Fin m → ℕ) (r : ℕ) (j : Fin m) :
    incomingMoves (residueBounds n (snoc t r)) j.castSucc =
      (incomingMoves (residueBounds n t) j).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h : ¬ Fin.last m < j.castSucc := by
      change ¬ m < j.val
      omega
    simp [ExtractionData.I, h]
  · simp [ExtractionData.I, widths_snoc]

/-- The last column receives exactly the active old indices. -/
private theorem incoming_snoc_last {m : ℕ} (n : ℕ) (t : Fin m → ℕ) (r : ℕ) :
    incomingMoves (residueBounds n (snoc t r)) (Fin.last m) =
      (active n t).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [ExtractionData.I]
  · simp [ExtractionData.I, residueBounds, ExtractionData.ofTypes, active]

/-- The difference product after insertion is the renamed old product times the new column. -/
private theorem D_snoc {m : ℕ} (n : ℕ) (t : Fin m → ℕ) (r : ℕ) :
    D (residueBounds n (snoc t r)) =
      MvPolynomial.rename Fin.castSucc (D (residueBounds n t)) *
        ∏ i ∈ active n t, (MvPolynomial.X (Fin.last m) - MvPolynomial.X i.castSucc) := by
  change (∏ j, ∏ i ∈ incomingMoves (residueBounds n (snoc t r)) j,
    (MvPolynomial.X j - MvPolynomial.X i)) = _
  rw [Fin.prod_univ_castSucc]
  unfold D
  simp only [incoming_snoc_castSucc, incoming_snoc_last, Finset.prod_map, Fin.coe_castSuccEmb,
    map_prod, map_sub, MvPolynomial.rename_X]

/-- The particle product after insertion is the renamed old product times the new column. -/
private theorem B_snoc {m : ℕ} (n : ℕ) (t : Fin m → ℕ) (r : ℕ) :
    B n (residueBounds n (snoc t r)) =
      MvPolynomial.rename Fin.castSucc (B n (residueBounds n t)) *
        ∏ p ∈ Finset.range (n - 1 - (active n t).card),
          (MvPolynomial.C (xVar (p + 1)) + MvPolynomial.X (Fin.last m)) := by
  change (∏ j, ∏ p ∈
    Finset.range (n - 1 - (incomingMoves (residueBounds n (snoc t r)) j).card),
      (MvPolynomial.C (xVar (p + 1)) + MvPolynomial.X j)) =
    MvPolynomial.rename Fin.castSucc (∏ j, ∏ p ∈
      Finset.range (n - 1 - (incomingMoves (residueBounds n t) j).card),
        (MvPolynomial.C (xVar (p + 1)) + MvPolynomial.X j)) * _
  rw [Fin.prod_univ_castSucc]
  simp only [incoming_snoc_castSucc, incoming_snoc_last, Finset.card_map, map_prod, map_add,
    MvPolynomial.rename_C, MvPolynomial.rename_X]

/-- Specializing a constant polynomial just renames its old variables. -/
private theorem joinLast_C {m : ℕ} (x : MovePolynomial m) :
    joinLast (C x) = MvPolynomial.rename Fin.castSucc x := by
  simp [joinLast]

/-- Specializing the univariate variable gives the last move variable. -/
private theorem joinLast_X {m : ℕ} : joinLast (m := m) X = MvPolynomial.X (Fin.last m) := by
  simp [joinLast]

/-- Mapping coefficients through a ring homomorphism maps the geometric parameter. -/
private theorem map_geometric {A B : Type*} [CommSemiring A] [CommSemiring B]
    {n : ℕ} (g : A →+* B) (L : ℕ) (z : A) :
    MvPowerSeries.map (σ := Fin n) g (H L z) = H L (g z) := by
  ext e
  simp only [MvPowerSeries.coeff_map, coeff_H]
  split <;> simp

/-- The last univariate extraction inserts a full reflected column and its geometric row. -/
@[tasep_schubert "lem_coeff_insert"]
theorem insertColumn {m n : ℕ} (t : Fin m → ℕ) (r : Fin n) (hr : 0 < r.val)
    (ht : ∀ i, r.val ≤ t i ∧ t i < n) :
    (seed n t).natDegree ≤ n - 1 ∧
    residueSeries (residueBounds n t) (carry n t *
      ddRhs n r.val (fun h => MvPolynomial.C (vVar n h)) (seed n t)) =
    residueSeries (residueBounds n (snoc t r.val)) (spectralIntegrand n (snoc t r.val)) := by
  obtain ⟨hL, _, hlast, hd, _, _, _⟩ := spliceLengths t r hr ht
  obtain ⟨hdegree, hreflect⟩ := seed_reflect t hd
  refine ⟨hdegree, ?_⟩
  let row : MvPowerSeries (Fin n) (Polynomial (MovePolynomial m)) :=
    MvPowerSeries.C ((seed n t).reflect (n - 1)) * H (r.val + 1) X
  have hcarry : MvPowerSeries.map joinLast (MvPowerSeries.map C (carry n t)) =
      MvPowerSeries.C (MvPolynomial.rename Fin.castSucc
        (D (residueBounds n t) * B n (residueBounds n t))) *
        ∏ i : Fin m, H ((ExtractionData.ofTypes n (snoc t r.val)).L i.castSucc)
          (MvPolynomial.X i.castSucc) := by
    rw [MvPowerSeries.map_map]
    simp only [carry, map_mul, MvPowerSeries.map_C, RingHom.comp_apply, joinLast_C, map_prod,
      map_geometric, MvPolynomial.rename_X, hL]
  have hintegrand : MvPowerSeries.map joinLast (MvPowerSeries.map C (carry n t) * row) =
      spectralIntegrand n (snoc t r.val) := by
    rw [map_mul, hcarry]
    dsimp only [row]
    simp only [map_mul, MvPowerSeries.map_C, map_geometric, joinLast_X, hreflect]
    unfold spectralIntegrand
    dsimp only
    rw [D_snoc, B_snoc, Fin.prod_univ_castSucc, hlast]
    simp only [map_mul, map_prod, map_add, map_sub, joinLast_C, joinLast_X, MvPolynomial.rename_C,
      MvPolynomial.rename_X, add_comm (MvPolynomial.X (Fin.last m))]
    ac_rfl
  have hroot : (fun k : Fin ((n - 1 - r.val) + 1) => MvPolynomial.C (vVar n (n - k.val))) =
      (fun k => (MvPolynomial.C (uVar (k.val + 1)) : MovePolynomial m)) := by
    funext k
    have hk : n + 1 - (n - k.val) = k.val + 1 := by have := k.isLt; omega
    simp only [vVar, hk]
  ext1 e
  simp only [coeff_residueSeries]
  rw [← hintegrand, MvPowerSeries.coeff_map, widths_snoc, ← residue_joinLast]
  congr 1
  -- In each convolution term the carried coefficient is constant in the last variable.
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [coeff_ddRhs, MvPowerSeries.coeff_map, Polynomial.C_mul', map_smul, smul_eq_mul,
    MvPowerSeries.coeff_C_mul, hroot]

end TasepSchubert.SpectralProof
