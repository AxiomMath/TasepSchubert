/-
Copyright (c) 2026 TasepSchubert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TasepSchubert Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TasepSchubert.Attr
public import TasepSchubert.Defs.Moves
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions

/-!
# Coefficient extraction for TASEP

The alphabets `xVar p` and `uVar k` use the paper's literal one-based subscripts. Move indices,
site indices, and entries of the word use `Fin`: an index `i` denotes paper index `i.val + 1`. Move
types `r j` are literal natural numbers, not shifted. The formulas accept move data directly; this
file does not encode permutations as moves.

The spectral variables are formal power series variables. Their coefficients are polynomials in
the move variables before extraction, and in the two base alphabets after extraction.
-/

@[expose] public section

open scoped BigOperators

namespace TasepSchubert

noncomputable section

/-- The coefficient ring for the residue API is the shared weight ring. -/
abbrev R := WeightPoly

/-- The sets `I_j` only use the widths, so the site count may be taken to be zero. -/
abbrev incomingMoves {m : ℕ} (b : Fin m → ℕ) : Fin m → Finset (Fin m) :=
  (⟨b⟩ : ExtractionData 0 m).I

/-- The cardinalities `d_j` only use the widths, so the site count may be taken to be zero. -/
abbrev incomingMoveCount {m : ℕ} (b : Fin m → ℕ) : Fin m → ℕ :=
  (⟨b⟩ : ExtractionData 0 m).d

/-- A power below the residue cutoff contributes nothing. -/
theorem residuePower_of_lt {A : Type*} [CommSemiring A] {b d : ℕ} (a : Fin (b + 1) → A)
    (hd : d < b) : residuePower b a d = 0 := ite_eq_right (not_le_of_gt hd)

/-- At or above the cutoff the residue is the indicated complete homogeneous function. -/
theorem residuePower_of_le {A : Type*} [CommSemiring A] {b d : ℕ} (a : Fin (b + 1) → A)
    (hd : b ≤ d) :
    residuePower b a d = MvPolynomial.eval a (MvPolynomial.hsymm (Fin (b + 1)) A (d - b)) :=
  ite_eq_left hd

/-- The univariate residue is linear in the coefficient of each monomial. -/
@[simp] theorem residueUnivariate_monomial {A : Type*} [CommSemiring A] (b : ℕ)
    (a : Fin (b + 1) → A) (d : ℕ) (c : A) :
    residueUnivariate b a (Polynomial.monomial d c) = c * residuePower b a d := by
  have hc : c • Polynomial.monomial d 1 = Polynomial.monomial d c := by
    rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← hc, map_smul, smul_eq_mul]
  congr 1
  simpa only [Polynomial.coe_basisMonomials, residueUnivariate] using
    (Polynomial.basisMonomials A).constr_basis A (residuePower b a) d

/-- The simultaneous residue multiplies the individual residues on each auxiliary monomial. -/
@[simp] theorem residue_monomial {m : ℕ} (b : Fin m → ℕ) (d : Fin m →₀ ℕ)
    (c : WeightPoly) :
    residue b (MvPolynomial.monomial d c) =
      c * ∏ j, residuePower (b j) (fun k => uVar (k.val + 1)) (d j) := by
  have hc : c • MvPolynomial.monomial d 1 = MvPolynomial.monomial d c := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← hc, map_smul, smul_eq_mul]
  congr 1
  simpa only [MvPolynomial.coe_basisMonomials, residue] using
    (MvPolynomial.basisMonomials (Fin m) WeightPoly).constr_basis WeightPoly
      (fun e => ∏ j, residuePower (b j) (fun k => uVar (k.val + 1)) (e j)) d

/-- The residue is the finite sum of the weighted auxiliary coefficients. -/
theorem residue_apply {m : ℕ} (b : Fin m → ℕ) (f : MovePolynomial m) :
    residue b f = ∑ d ∈ f.support,
      f.coeff d * ∏ j, residuePower (b j) (fun k => uVar (k.val + 1)) (d j) := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  simp only [map_sum, residue_monomial]

/-- The coefficient of a site monomial in the product of geometric series `H_L`. -/
@[simp] theorem coeff_H {A : Type*} [CommSemiring A] {n : ℕ} (L : ℕ) (z : A)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (H L z) =
      if d.support ⊆ Finset.univ.filter (fun c : Fin n => c.val < L) then
        z ^ d.sum (fun _ e => e)
      else 0 := rfl

/-- Each `H_L` has constant coefficient `1`. -/
@[simp] theorem constantCoeff_H {A : Type*} [CommSemiring A] {n : ℕ} (L : ℕ) (z : A) :
    MvPowerSeries.constantCoeff (H (n := n) L z) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [coeff_H]

/-- Taking a site coefficient commutes with the simultaneous residue. -/
@[simp] theorem coeff_residueSeries {m n : ℕ} (b : Fin m → ℕ)
    (F : MvPowerSeries (Fin n) (MovePolynomial m)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (residueSeries b F) = residue b (MvPowerSeries.coeff d F) := rfl

/-- The product `Q_{>i}(t)` over labels strictly larger than the literal number `i`. -/
def Qgt (n i : ℕ) : Polynomial WeightPoly :=
  ∏ h ∈ (Finset.range n).filter (fun h => i ≤ h), Q n (h + 1)

/-- The coefficients of `ddRhs` are individual univariate residue extractions. -/
theorem coeff_ddRhs {A : Type*} [CommSemiring A] (n r : ℕ) (a : ℕ → A) (f : Polynomial A)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (ddRhs n r a f) =
      residueUnivariate (n - 1 - r) (fun k => a (n - k.val))
        (f.reflect (n - 1) * MvPowerSeries.coeff d (H (r + 1) Polynomial.X)) := by
  change residueUnivariate _ _
    (MvPowerSeries.coeff d (MvPowerSeries.C (f.reflect (n - 1)) * H (r + 1) Polynomial.X)) = _
  rw [MvPowerSeries.coeff_C_mul]

end

end TasepSchubert

end
