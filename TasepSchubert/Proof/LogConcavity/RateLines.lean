/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.MatrixLocus
public import TasepSchubert.Proof.LogConcavity.CoordinateLines
import TasepSchubert.Proof.Encoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The character lines producing the rate product

One line is used for each occurrence in the defining product for `eta`, not just for each
pair of labels occurring at least once. Thus the coordinate product keeps the multiplicities.
-/

public section

namespace TasepSchubert

open MvPolynomial AffineGeometry MatrixDegeneration

/-- Index set of the additional lines in the ordinary or marked ambient representation. -/
abbrev RateLine {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  Σ r : (Finset.Icc 1 (n - 2)), Σ _h : cSet w r, ↥(Finset.Icc 1 (r : ℕ))

/-- The two finite-alphabet indices of a rate occurrence, in zero-based coordinates. -/
def rateLineIndices {n : ℕ} {w : Equiv.Perm (Fin n)} (a : RateLine w) :
    Fin (n - 1) × Fin (n - 1) := by
  obtain ⟨r, h, p⟩ := a
  have hr := Finset.mem_Icc.mp r.property
  have hp := Finset.mem_Icc.mp p.property
  have hh := mem_cSet_bounds w h.property
  exact (⟨p.val - 1, by omega⟩, ⟨n - h.val, by omega⟩)

/-- Read a character polynomial on the finite matrix alphabet as a literal-subscript rate. -/
theorem matrixBasisToWeightPoly_rate_line {n : ℕ} {w : Equiv.Perm (Fin n)} (a : RateLine w) :
    matrixBasisToWeightPoly (characterForm (integralWeight
      (matrixWeight (rateLineIndices a).1 (rateLineIndices a).2))) =
      particleRate n a.2.2 a.2.1 := by
  obtain ⟨r, h, p⟩ := a
  have hp := (Finset.mem_Icc.mp p.property).1
  have hh := mem_cSet_bounds w h.property
  simp only [rateLineIndices, matrixWeight, map_add, integralWeight_single, characterForm_single,
    Nat.cast_one, one_zsmul, matrixBasisToWeightPoly, rename_X, Sum.map_inl, Sum.map_inr,
    particleRate, jumpRate, xVar, uVar]
  congr 3 <;> omega

/-- The complete product of normal weights, in the finite matrix alphabet. -/
@[expose] noncomputable def finiteEta {n : ℕ} (w : Equiv.Perm (Fin n)) :
    MvPolynomial (MatrixBasis n) ℤ :=
  ∏ a : RateLine w, characterForm (integralWeight
    (matrixWeight (rateLineIndices a).1 (rateLineIndices a).2))

/-- Returning the finite product to the literal particle subscripts gives exactly `eta`. -/
theorem matrixBasisToWeightPoly_finiteEta {n : ℕ} (w : Equiv.Perm (Fin n)) :
    matrixBasisToWeightPoly (finiteEta w) = eta w := by
  classical
  simp only [finiteEta, map_prod, matrixBasisToWeightPoly_rate_line, eta, RateLine,
    Fintype.prod_sigma]
  have h {α : Type} (s : Finset α) (f : α → WeightPoly) :
      (∏ i : s, f i.val) = ∏ i ∈ s, f i :=
    (Finset.prod_coe_sort_eq_attach s (fun i => f i.val)).trans (Finset.prod_attach s f)
  rw [← h (Finset.Icc 1 (n - 2)) (fun r =>
    ∏ j ∈ cSet w r, ∏ p ∈ Finset.Icc 1 r, particleRate n p j)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← h (cSet w r) (fun j => ∏ p ∈ Finset.Icc 1 (r : ℕ), particleRate n p j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact h (Finset.Icc 1 (r : ℕ)) (fun p => particleRate n p j.val)

/-- The ideal of a set of complex points is reduced, so irreducibility of its zero set
supplies the prime ideal required by the positive-multidegree input. -/
theorem imageIdeal_isPrime_of_irreducible {ι : Type} [Finite ι] (S : Set (ι → ℂ))
    (h : AffineGeometry.IsIrreducible (imageIdeal S)) : (imageIdeal S).IsPrime := by
  have hr : (vanishingIdeal ℂ S).radical = vanishingIdeal ℂ S := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le S))
      (le_vanishingIdeal_zeroLocus _)
  simpa only [AffineGeometry.IsIrreducible, imageIdeal, hr] using h

/-- The covolume part of Theorem 2.5 from the matrix image data of Proposition 5.1 and
Corollary 5.2, for both the reduced and full finite-alphabet polynomials. -/
theorem matrix_multidegrees_covolume (hgeom : MultidegreeCovolumeInput)
    (hprod : CoordinateProductMultidegreeInput.{0, 0, 0}) {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : MvPolynomial (MatrixBasis n) ℤ} (hI : AffineGeometry.IsIrreducible
      (MatrixLocus.matrixIdeal w)) (hP : MatrixLocus.HasMatrixMultidegree w P) :
    IsCovolume (MvPolynomial.map (Int.castRingHom ℝ) P) ∧
      IsCovolume (MvPolynomial.map (Int.castRingHom ℝ) (P * finiteEta w)) := by
  have hprime := imageIdeal_isPrime_of_irreducible _ hI
  let v (a : RateLine w) := matrixWeight (rateLineIndices a).1 (rateLineIndices a).2
  have hv (a : RateLine w) : v a ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (Sum.inl (rateLineIndices a).1)
    simp [v, matrixWeight] at he
  exact ⟨hgeom _ _ P hprime hP, isCovolume_multidegree_mul_characters hgeom hprod
    (fun i : MatrixLocus.MatrixCoordinate n (MatrixLocus.moveNumber w) => matrixWeight i.2.1 i.2.2)
    v hv hprime hP⟩

end TasepSchubert
