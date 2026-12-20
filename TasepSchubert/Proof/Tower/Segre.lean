/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Residue
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TasepSchubert.Proof.Examples.Homogeneous

/-!
# One-stage Segre coefficient and the incoming differences

This is the algebraic step of Lemma 4.2. It works in any commutative ring and uses no
formal division: the complete homogeneous series is an inverse of the product of the
linear Chern factors. The cut-off coefficient convention records exactly which degrees
push forward to zero.
-/

@[expose] public section

namespace TasepSchubert.Tower

open MvPolynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The series of complete homogeneous symmetric functions in the indicated roots. -/
noncomputable def completeSeries {n : ℕ} (u : Fin n → R) : PowerSeries R :=
  PowerSeries.mk fun q => eval u (hsymm (Fin n) R q)

/-- A linear Chern factor for a bundle whose dual line has root `x`. -/
noncomputable def chernFactor (x : R) : PowerSeries R := 1 - PowerSeries.C x * PowerSeries.X

/-- Removing the last root from the complete series cancels one linear Chern factor. -/
private theorem completeSeries_cancel {n : ℕ} (u : Fin (n + 1) → R) :
    chernFactor (u (Fin.last n)) * completeSeries u = completeSeries (u ∘ Fin.castSucc) := by
  ext q
  simp only [chernFactor, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases q with
  | zero => simp [completeSeries]
  | succ q =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [completeSeries, PowerSeries.coeff_mk]
    exact sub_eq_of_eq_add (Examples.eval_hsymm_fin_succ n q u)

/-- The complete series is the reciprocal of the total Chern polynomial of the flagged bundle. -/
theorem prod_chernFactor_mul_completeSeries {n : ℕ} (u : Fin n → R) :
    (∏ i, chernFactor (u i)) * completeSeries u = 1 := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, one_mul]
    ext q
    cases q with
    | zero => simp [completeSeries]
    | succ q => simp [completeSeries, hsymm]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, mul_assoc, completeSeries_cancel]
    exact ih (u ∘ Fin.castSucc)

/-- The coefficient of degree `k - b`, with negative degrees interpreted as zero. -/
noncomputable def shiftedCoeff (b k : ℕ) (P : PowerSeries R) : R :=
  if b ≤ k then PowerSeries.coeff (k - b) P else 0

/-- Multiplication by a linear Chern factor is a finite difference even at the cutoff. -/
private theorem shiftedCoeff_step (b k : ℕ) (x : R) (P : PowerSeries R) :
    shiftedCoeff b (k + 1) (chernFactor x * P) =
      shiftedCoeff b (k + 1) P - x * shiftedCoeff b k P := by
  by_cases h : b ≤ k
  · have he : k + 1 - b = (k - b) + 1 := by omega
    simp [shiftedCoeff, h, show b ≤ k + 1 by omega, he, chernFactor, sub_mul, mul_assoc,
      PowerSeries.coeff_succ_X_mul]
  · by_cases he : b = k + 1
    · subst b
      simp [shiftedCoeff, chernFactor, sub_mul, mul_assoc]
    · simp [shiftedCoeff, h, show ¬b ≤ k + 1 by omega]

/-- One stage of the residue computation. For `s = Iⱼ` one has `s.card = dⱼ`, so the
coefficient on the right has degree `a - (bⱼ - dⱼ)`, the exponent above the fiber dimension.
The numerator consists of the uncancelled earlier flag roots. -/
theorem residue_incoming_differences {ι : Type*} (b : ℕ) (u : Fin (b + 1) → R)
    (z : ι → R) (s : Finset ι) (a : ℕ) :
    residueUnivariate b u (Polynomial.X ^ a * ∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))) =
      shiftedCoeff b (a + s.card) ((∏ i ∈ s, chernFactor (z i)) * completeSeries u) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp [Polynomial.X_pow_eq_monomial, residueUnivariate_monomial, residuePower, completeSeries,
      shiftedCoeff]
  | @insert i s hi ih =>
    let P : Polynomial R := ∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))
    have he : Polynomial.X ^ a * ((Polynomial.X - Polynomial.C (z i)) * P) =
        Polynomial.X ^ (a + 1) * P - Polynomial.C (z i) * (Polynomial.X ^ a * P) := by ring
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, he,
      map_sub, Polynomial.C_mul', map_smul, smul_eq_mul, ← Nat.add_assoc a s.card 1, mul_assoc,
      shiftedCoeff_step]
    change residueUnivariate b u (Polynomial.X ^ (a + 1) * P) -
      z i * residueUnivariate b u (Polynomial.X ^ a * P) = _
    rw [ih, ih, Nat.add_right_comm a 1]

end TasepSchubert.Tower
