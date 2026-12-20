/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Data.Finsupp.Ext
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Affine geometry for matrix and marked incidence images

A closed subscheme of affine space is specified by its ideal, not only its points. For a reduced
image given as a set of complex points, take the vanishing ideal of that set. This distinction
allows the special fiber of a degeneration to retain its generic multiplicities.

We grade variables by the weights of the coordinate *directions*, reversing the characters of
coordinate functions. With this convention a coordinate hyperplane contributes its normal
weight. The multidegree is specified by the Hilbert numerator of the weighted coordinate ring.
- We use a nonnegative grading with no zero variable weights to form the Hilbert series.
- A signed grading can be treated by an invertible integral basis change, followed by a return
  to the original characters in the resulting polynomial.
-/

@[expose] public section

noncomputable section

namespace TasepSchubert.AffineGeometry

open CategoryTheory MvPolynomial
open scoped BigOperators

variable {K ι M χ : Type*}

/-- The affine scheme cut out by the given ideal, with its possibly nonreduced structure. -/
def scheme [CommRing K] (I : Ideal (MvPolynomial ι K)) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (MvPolynomial ι K ⧸ I))

/-- The reduced ideal of a set of affine points; its zero locus is the Zariski closure. -/
def imageIdeal [Field K] (S : Set (ι → K)) : Ideal (MvPolynomial ι K) :=
  MvPolynomial.vanishingIdeal K S

/-- The affine scheme has irreducible underlying space, including when it is nonreduced. -/
def IsIrreducible [CommRing K] (I : Ideal (MvPolynomial ι K)) : Prop := I.radical.IsPrime

/-- Ambient codimension of a nonempty closed subscheme, measured by Krull dimension. -/
def HasCodimension [Field K] [Finite ι] (I : Ideal (MvPolynomial ι K)) (c : ℕ) : Prop :=
  ringKrullDim (MvPolynomial ι K ⧸ I) + (c : WithBot ℕ∞) = (Nat.card ι : ℕ∞)

/-- Birationality of the given morphism, not just of its source and target: it restricts to
an isomorphism between dense opens. For a projection use the actual forgetful morphism. -/
def IsBirationalProjection {Z Y : AlgebraicGeometry.Scheme} (f : Z ⟶ Y) : Prop :=
  ∃ e : Z.PartialIso Y, e.source.ι ≫ f = e.iso.hom ≫ e.target.ι

/-- Generic multiplicity of a component: the length of the local ring at its generic point,
as a module over itself. Here the component is given as a minimal prime of the ambient ideal. -/
def genericMultiplicity [CommRing K] (I : Ideal (MvPolynomial ι K))
    (p : Ideal (MvPolynomial ι K)) (hp : p ∈ I.minimalPrimes) : ℕ∞ := by
  letI : p.IsPrime := hp.1.1
  letI := Ideal.isPrime_map_quotientMk_of_isPrime (I := I) hp.1.2
  exact Module.length (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
    (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))

/-- The top-dimensional components as minimal primes in the ambient polynomial ring. -/
def topComponents [Field K] (I : Ideal (MvPolynomial ι K)) :
    Set (Ideal (MvPolynomial ι K)) :=
  {p ∈ I.minimalPrimes | ringKrullDim (MvPolynomial ι K ⧸ p) =
    ringKrullDim (MvPolynomial ι K ⧸ I)}

/-- Invariance for a diagonal split torus, expressed as homogeneity for its character grading.
Here `M` can be the character lattice itself or a monoid embedding into it. -/
def IsTorusInvariant [CommRing K] [AddCommMonoid M] (w : ι → M)
    (I : Ideal (MvPolynomial ι K)) : Prop := by
  classical
  exact ∀ p ∈ I, ∀ a, weightedHomogeneousComponent w a p ∈ I

/-- The degree `a` piece of the coordinate ring, the image of the ambient degree `a` piece. -/
def coordinatePiece [CommRing K] [AddCommMonoid M] (w : ι → M)
    (I : Ideal (MvPolynomial ι K)) (a : M) : Submodule K (MvPolynomial ι K ⧸ I) :=
  (weightedHomogeneousSubmodule K w a).map (Ideal.Quotient.mkₐ K I).toLinearMap

/-- Total exponent of a nonnegative character, used to coarsen its multigrading. -/
private def totalExponent : (χ →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℕ

/-- The graded pieces used in the Hilbert series are finite-dimensional: each is a quotient
of a subspace of a single piece in the positive coarsened grading. -/
theorem coordinatePiece_finite [Field K] [Finite ι] (w : ι → χ →₀ ℕ)
    (hw : ∀ i, w i ≠ 0) (I : Ideal (MvPolynomial ι K)) (a : χ →₀ ℕ) :
    Module.Finite K (coordinatePiece w I a) := by
  have hdeg : ∀ i, totalExponent (w i) ≠ 0 := fun i ↦ by
    rw [totalExponent, Finsupp.liftAddHom_apply]
    exact (Finsupp.sum_pos (g := fun _ v ↦ v) (fun _ hj ↦
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (hw i)).ne'
  have hle : weightedHomogeneousSubmodule K w a ≤
      weightedHomogeneousSubmodule K (totalExponent ∘ w) (totalExponent a) := by
    intro p hp
    rw [mem_weightedHomogeneousSubmodule] at hp ⊢
    intro d hd
    rw [← hp hd, Finsupp.weight_apply, Finsupp.weight_apply, map_finsuppSum]
    simp only [Function.comp_apply, map_nsmul]
  exact Module.Finite.of_fg
    (((weightedHomogeneousSubmodule_fg K _ hdeg (totalExponent a)).of_le hle).map _)

/-- The Hilbert series with coefficient at `a` the dimension of the degree `a` piece.
Use with nonzero nonnegative weights, so that these pieces are finite-dimensional. -/
def hilbertSeries [Field K] (w : ι → χ →₀ ℕ) (I : Ideal (MvPolynomial ι K)) :
    MvPowerSeries χ ℤ :=
  fun a ↦ (Module.finrank K (coordinatePiece w I a) : ℤ)

/-- The ambient denominator `∏ᵢ (1 - t^(w i))` of the multigraded Hilbert series. -/
def hilbertDenominator [Fintype ι] (w : ι → χ →₀ ℕ) : MvPolynomial χ ℤ :=
  ∏ i, (1 - monomial (w i) 1)

/-- A polynomial Hilbert numerator is characterized by multiplying the actual Hilbert series
by the ambient denominator. No existence theorem for Hilbert numerators is assumed. -/
def IsHilbertNumerator [Field K] [Fintype ι] (w : ι → χ →₀ ℕ)
    (I : Ideal (MvPolynomial ι K)) (N : MvPolynomial χ ℤ) : Prop :=
  (N : MvPowerSeries χ ℤ) = (hilbertDenominator w : MvPowerSeries χ ℤ) * hilbertSeries w I

/-- There is at most one polynomial Hilbert numerator for the given ideal and weights. -/
theorem IsHilbertNumerator.unique [Field K] [Fintype ι] {w : ι → χ →₀ ℕ}
    {I : Ideal (MvPolynomial ι K)} {N N' : MvPolynomial χ ℤ}
    (h : IsHilbertNumerator w I N) (h' : IsHilbertNumerator w I N') : N = N' := by
  have eq : (N : MvPowerSeries χ ℤ) = (N' : MvPowerSeries χ ℤ) := h.trans h'.symm
  exact MvPolynomial.ext _ _ fun a ↦ by
    simpa only [MvPolynomial.coeff_coe] using congrArg (MvPowerSeries.coeff a) eq

/-- Substitute `tⱼ = 1 - zⱼ` and take the codimension-degree part of a Hilbert numerator. -/
def multidegreeOfNumerator (c : ℕ) (N : MvPolynomial χ ℤ) : MvPolynomial χ ℤ :=
  homogeneousComponent c (aeval (fun j ↦ 1 - X j) N)

/-- The multidegree in a basis where all the direction weights are nonnegative and nonzero.
The empty subscheme has zero multidegree. For a nonempty subscheme this extracts the
codimension-degree part of the substituted Hilbert numerator. -/
def HasPositiveMultidegree [Field K] [Fintype ι] (w : ι → χ →₀ ℕ)
    (I : Ideal (MvPolynomial ι K)) (P : MvPolynomial χ ℤ) : Prop :=
  (∀ i, w i ≠ 0) ∧ IsTorusInvariant w I ∧
    ((I = ⊤ ∧ P = 0) ∨ ∃ c N,
      HasCodimension I c ∧ IsHilbertNumerator w I N ∧ P = multidegreeOfNumerator c N)

/-- Include nonnegative weight coordinates in the integral character lattice. -/
def integralWeight : (χ →₀ ℕ) →+ (χ →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- Inclusion of nonnegative characters preserves basis vectors. -/
@[simp] theorem integralWeight_single (j : χ) (m : ℕ) :
    integralWeight (Finsupp.single j m) = Finsupp.single j (m : ℤ) := by
  simp [integralWeight]

/-- Distinct nonnegative multidegrees remain distinct in the character lattice. -/
theorem integralWeight_injective : Function.Injective (integralWeight (χ := χ)) :=
  Finsupp.mapRange_injective _ (map_zero _) Int.ofNat_injective

/-- The degree-one polynomial representing a character in the chosen basis. -/
def characterForm : (χ →₀ ℤ) →+ MvPolynomial χ ℤ :=
  Finsupp.liftAddHom fun j ↦ zmultiplesAddHom _ (X j)

/-- The character polynomial of a multiple of a basis vector is a multiple of a variable. -/
@[simp] theorem characterForm_single (j : χ) (m : ℤ) :
    characterForm (Finsupp.single j m) = m • X j := by
  simp [characterForm, zmultiplesAddHom_apply]

/-- The substitution on character polynomials induced by a map on the character lattice. -/
def changeCharacterVariables {χ' : Type*} (e : (χ →₀ ℤ) →+ (χ' →₀ ℤ)) :
    MvPolynomial χ ℤ →ₐ[ℤ] MvPolynomial χ' ℤ :=
  aeval fun j ↦ characterForm (e (Finsupp.single j 1))

/-- A variable maps to the linear form of the corresponding transformed character. -/
@[simp] theorem changeCharacterVariables_X {χ' : Type*} (e : (χ →₀ ℤ) →+ (χ' →₀ ℤ))
    (j : χ) : changeCharacterVariables e (X j) = characterForm (e (Finsupp.single j 1)) := by
  simp [changeCharacterVariables]

/-- Change of character variables agrees with the lattice map on every linear character. -/
theorem changeCharacterVariables_form {χ' : Type*} (e : (χ →₀ ℤ) →+ (χ' →₀ ℤ))
    (a : χ →₀ ℤ) : changeCharacterVariables e (characterForm a) = characterForm (e a) := by
  suffices h : (changeCharacterVariables e).toAddMonoidHom.comp characterForm =
      characterForm.comp e from congrArg (fun f : (χ →₀ ℤ) →+ _ ↦ f a) h
  apply Finsupp.addHom_ext
  intro j m
  have h : Finsupp.single j m = m • (Finsupp.single j 1 : χ →₀ ℤ) := by simp
  change changeCharacterVariables e (characterForm (Finsupp.single j m)) = _
  rw [h]
  simp only [map_zsmul, characterForm_single, one_zsmul, changeCharacterVariables_X]
  rfl

/-- An integral character basis change induces an algebra equivalence on character polynomials. -/
def characterPolynomialEquiv {χ' : Type*} (e : (χ →₀ ℤ) ≃+ (χ' →₀ ℤ)) :
    MvPolynomial χ ℤ ≃ₐ[ℤ] MvPolynomial χ' ℤ :=
  AlgEquiv.ofAlgHom (changeCharacterVariables e.toAddMonoidHom)
    (changeCharacterVariables e.symm.toAddMonoidHom)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      simp [AlgHom.comp_apply, changeCharacterVariables_form])
    (by
      apply MvPolynomial.algHom_ext
      intro j
      simp [AlgHom.comp_apply, changeCharacterVariables_form])

/-- The polynomial equivalence acts on variables by the induced linear substitution. -/
@[simp] theorem characterPolynomialEquiv_X {χ' : Type*} (e : (χ →₀ ℤ) ≃+ (χ' →₀ ℤ))
    (j : χ) : characterPolynomialEquiv e (X j) = characterForm (e (Finsupp.single j 1)) :=
  changeCharacterVariables_X e.toAddMonoidHom j

/-- Multidegree for signed weights in a specified basis: compute using an integral change of
basis `e` where the weights are nonnegative and transport the answer back by `e.symm`. -/
def HasTorusMultidegree [Field K] [Fintype ι] {χ' : Type*} (w : ι → χ →₀ ℤ)
    (I : Ideal (MvPolynomial ι K)) (e : (χ →₀ ℤ) ≃+ (χ' →₀ ℤ))
    (P : MvPolynomial χ ℤ) : Prop :=
  ∃ v : ι → χ' →₀ ℕ, (∀ i, integralWeight (v i) = e (w i)) ∧
    HasPositiveMultidegree v I (characterPolynomialEquiv e P)

/-- The character basis for the matrix space. `Fin` indices are paper subscripts minus one. -/
abbrev MatrixBasis (n : ℕ) := Fin (n - 1) ⊕ Fin (n - 1)

/-- The matrix basis with one additional basis character for each marked site. -/
abbrev MarkedBasis (n : ℕ) := MatrixBasis n ⊕ Fin n

/-- The nonnegative weight `xₚ + uₖ` of a matrix entry in row `p`, column `k`. -/
def matrixWeight {n : ℕ} (p k : Fin (n - 1)) : MatrixBasis n →₀ ℕ :=
  Finsupp.single (.inl p) 1 + Finsupp.single (.inr k) 1

/-- Multidegree of a closed subscheme of matrix tuples, given the row and column of each
ambient coordinate. The index of the matrix itself does not affect the weight. -/
def HasMatrixMultidegree [Field K] [Fintype ι] {n : ℕ}
    (row col : ι → Fin (n - 1)) (I : Ideal (MvPolynomial ι K))
    (P : MvPolynomial (MatrixBasis n) ℤ) : Prop :=
  HasPositiveMultidegree (fun i ↦ matrixWeight (row i) (col i)) I P

/-- Translate matrix character polynomials to the countable alphabets with literal subscripts. -/
def matrixBasisToWeightPoly {n : ℕ} :
    MvPolynomial (MatrixBasis n) ℤ →ₐ[ℤ] MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  rename (Sum.map (fun p ↦ p.val + 1) (fun k ↦ k.val + 1))

/-- Translate marked character polynomials to site polynomials with those coefficient alphabets. -/
def markedBasisToSitePoly {n : ℕ} : MvPolynomial (MarkedBasis n) ℤ →ₐ[ℤ]
    MvPolynomial (Fin n) (MvPolynomial (ℕ ⊕ ℕ) ℤ) :=
  aeval (Sum.elim (fun j ↦ C (matrixBasisToWeightPoly (X j))) X)

/-- The sum of the second-alphabet characters in the marked lattice. -/
def markedUSum (n : ℕ) : MarkedBasis n →₀ ℤ :=
  ∑ k : Fin (n - 1), Finsupp.single (.inl (.inr k)) 1

/-- Sum of the coefficients in the site alphabet of a character. -/
def markedSiteTotal (n : ℕ) : (MarkedBasis n →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (Sum.elim (fun _ ↦ 0) (fun _ ↦ AddMonoidHom.id ℤ))

/-- The second alphabet has zero site coefficients. -/
@[simp] private theorem markedSiteTotal_markedUSum (n : ℕ) :
    markedSiteTotal n (markedUSum n) = 0 := by
  simp only [markedUSum, map_sum, markedSiteTotal, Finsupp.liftAddHom_apply_single]
  simp

/-- The integral shear adding the total second alphabet to each site. Its inverse subtracts
that same sum from each site character; in particular this does not identify any characters. -/
def markedCharacterChange (n : ℕ) :
    (MarkedBasis n →₀ ℤ) ≃+ (MarkedBasis n →₀ ℤ) where
  toFun a := a + markedSiteTotal n a • markedUSum n
  invFun a := a - markedSiteTotal n a • markedUSum n
  left_inv a := by simp
  right_inv a := by simp
  map_add' a b := by simp [add_smul, add_add_add_comm]

/-- The shear fixes every matrix basis character. -/
@[simp] theorem markedCharacterChange_matrix {n : ℕ} (j : MatrixBasis n) :
    markedCharacterChange n (Finsupp.single (.inl j) 1) = Finsupp.single (.inl j) 1 := by
  change Finsupp.single (.inl j) 1 +
    markedSiteTotal n (Finsupp.single (.inl j) 1) • markedUSum n = _
  simp only [markedSiteTotal, Finsupp.liftAddHom_apply_single]
  simp

/-- The shear adds the sum of the second alphabet to each site basis character. -/
@[simp] theorem markedCharacterChange_site {n : ℕ} (c : Fin n) :
    markedCharacterChange n (Finsupp.single (.inr c) 1) =
      Finsupp.single (.inr c) 1 + markedUSum n := by
  change Finsupp.single (.inr c) 1 +
    markedSiteTotal n (Finsupp.single (.inr c) 1) • markedUSum n = _
  simp only [markedSiteTotal, Finsupp.liftAddHom_apply_single]
  simp

/-- In the polynomial ring, the change of characters is the paper's site translation. -/
theorem markedCharacterPolynomial_site {n : ℕ} (c : Fin n) :
    characterPolynomialEquiv (markedCharacterChange n) (X (.inr c)) =
      X (.inr c) + ∑ k : Fin (n - 1), X (.inl (.inr k)) := by
  simp [markedUSum, map_sum]

/-- The three types of weighted coordinates of the marked ambient space. Each actual coordinate
is assigned a type, so distinct coordinates can carry the same character. -/
inductive MarkedWeightKind (n : ℕ) where
  /-- An entry in any matrix, indexed by row and column. -/
  | matrix (p k : Fin (n - 1))
  /-- A coordinate of the covector at site `c` in row `p`. -/
  | covector (c : Fin n) (p : Fin (n - 1))
  /-- A coordinate of the vector at site `c`, from a copy of the `k`th column line. -/
  | vector (c : Fin n) (k : Fin (n - 1))

/-- The direction characters of the marked ambient space before changing the basis. -/
def MarkedWeightKind.weight {n : ℕ} : MarkedWeightKind n → (MarkedBasis n →₀ ℤ)
  | .matrix p k => Finsupp.single (.inl (.inl p)) 1 + Finsupp.single (.inl (.inr k)) 1
  | .covector c p => Finsupp.single (.inr c) 1 + Finsupp.single (.inl (.inl p)) 1
  | .vector c k => Finsupp.single (.inr c) 1 - Finsupp.single (.inl (.inr k)) 1

/-- The same weights after the shear, now expressed with nonnegative coefficients. -/
def MarkedWeightKind.positiveWeight {n : ℕ} : MarkedWeightKind n → (MarkedBasis n →₀ ℕ)
  | .matrix p k => Finsupp.single (.inl (.inl p)) 1 + Finsupp.single (.inl (.inr k)) 1
  | .covector c p => Finsupp.single (.inr c) 1 + Finsupp.single (.inl (.inl p)) 1 +
      ∑ k : Fin (n - 1), Finsupp.single (.inl (.inr k)) 1
  | .vector c k => Finsupp.single (.inr c) 1 +
      ∑ i ∈ Finset.univ.erase k, Finsupp.single (.inl (.inr i)) 1

/-- The explicit nonnegative weights are exactly the images of the original signed weights. -/
theorem MarkedWeightKind.positiveWeight_eq {n : ℕ} (j : MarkedWeightKind n) :
    integralWeight j.positiveWeight = markedCharacterChange n j.weight := by
  cases j with
  | matrix p k => simp [MarkedWeightKind.positiveWeight, MarkedWeightKind.weight]
  | covector c p =>
    simp [MarkedWeightKind.positiveWeight, MarkedWeightKind.weight, markedUSum, map_sum,
      add_right_comm]
  | vector c k =>
    simp [MarkedWeightKind.positiveWeight, MarkedWeightKind.weight, markedUSum, map_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), add_sub_assoc]

/-- The nonnegative weights in the changed basis are never zero. -/
theorem MarkedWeightKind.positiveWeight_ne_zero {n : ℕ} (j : MarkedWeightKind n) :
    j.positiveWeight ≠ 0 := by
  intro h
  cases j with
  | matrix p k =>
    have hh := congrArg (fun a : MarkedBasis n →₀ ℕ ↦ a (.inl (.inl p))) h
    simp [MarkedWeightKind.positiveWeight] at hh
  | covector c p =>
    have hh := congrArg (fun a : MarkedBasis n →₀ ℕ ↦ a (.inr c)) h
    simp [MarkedWeightKind.positiveWeight] at hh
  | vector c k =>
    have hh := congrArg (fun a : MarkedBasis n →₀ ℕ ↦ a (.inr c)) h
    simp [MarkedWeightKind.positiveWeight] at hh

/-- The multidegree in the original marked characters, computed in the sheared basis. -/
def HasMarkedMultidegree [Field K] [Fintype ι] {n : ℕ} (w : ι → MarkedWeightKind n)
    (I : Ideal (MvPolynomial ι K)) (P : MvPolynomial (MarkedBasis n) ℤ) : Prop :=
  HasPositiveMultidegree (fun i ↦ (w i).positiveWeight) I
    (characterPolynomialEquiv (markedCharacterChange n) P)

/-- The marked specialization computes the signed multidegree via the stated integral shear. -/
theorem hasMarkedMultidegree_iff [Field K] [Fintype ι] {n : ℕ} (w : ι → MarkedWeightKind n)
    (I : Ideal (MvPolynomial ι K)) (P : MvPolynomial (MarkedBasis n) ℤ) :
    HasMarkedMultidegree w I P ↔
      HasTorusMultidegree (fun i ↦ (w i).weight) I (markedCharacterChange n) P := by
  refine ⟨fun h ↦
    ⟨fun i ↦ (w i).positiveWeight, fun i ↦ (w i).positiveWeight_eq, h⟩, ?_⟩
  rintro ⟨v, hv, h⟩
  obtain rfl : v = (fun i ↦ (w i).positiveWeight) :=
    funext fun i ↦ integralWeight_injective ((hv i).trans (w i).positiveWeight_eq.symm)
  exact h

/-- The scheme-theoretic fiber at `t = a`, via extension of the family ideal along evaluation.
The parameter `t` is the univariate variable in the coefficients. -/
def fiberIdeal [CommRing K] (L : Ideal (MvPolynomial ι (Polynomial K))) (a : K) :
    Ideal (MvPolynomial ι K) :=
  L.map (MvPolynomial.map (Polynomial.evalRingHom a))

/-- Restriction of a family ideal to the punctured parameter line by inverting `t`. -/
def puncturedIdeal [CommRing K] (L : Ideal (MvPolynomial ι (Polynomial K))) :
    Ideal (MvPolynomial ι (LaurentPolynomial K)) :=
  L.map (MvPolynomial.map Polynomial.toLaurent)

/-- The constant family over the punctured line associated to a closed affine subscheme. -/
def constantPuncturedIdeal [CommRing K] (I : Ideal (MvPolynomial ι K)) :
    Ideal (MvPolynomial ι (LaurentPolynomial K)) :=
  I.map (MvPolynomial.map LaurentPolynomial.C)

/-- The embedded family `L` is a torus-equivariant flat degeneration from `I` to `J`.
The torus acts trivially on the parameter. The family is flat over `K[t]`, has special fiber
`J`, has fiber `I` at `1`, and admits a graded trivialization over the punctured line. -/
def IsEquivariantFlatFamily [Field K] [AddCommMonoid M] (w : ι → M)
    (I J : Ideal (MvPolynomial ι K)) (L : Ideal (MvPolynomial ι (Polynomial K))) : Prop :=
  IsTorusInvariant w L ∧ Module.Flat (Polynomial K) (MvPolynomial ι (Polynomial K) ⧸ L) ∧
  fiberIdeal L 0 = J ∧ fiberIdeal L 1 = I ∧
  ∃ e : (MvPolynomial ι (LaurentPolynomial K) ⧸ puncturedIdeal L) ≃ₐ[LaurentPolynomial K]
      (MvPolynomial ι (LaurentPolynomial K) ⧸ constantPuncturedIdeal I),
    ∀ a, (coordinatePiece w (puncturedIdeal L) a).map e.toLinearMap =
      coordinatePiece w (constantPuncturedIdeal I) a

/-- Existence of a torus-equivariant flat family degenerating `I` to `J`. Use
`IsEquivariantFlatFamily` to specify a single family that works for multiple tori. -/
def EquivariantFlatDegeneration [Field K] [AddCommMonoid M] (w : ι → M)
    (I J : Ideal (MvPolynomial ι K)) : Prop :=
  ∃ L, IsEquivariantFlatFamily w I J L

end TasepSchubert.AffineGeometry
