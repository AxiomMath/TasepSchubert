/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr

public import TasepSchubert.Defs.AffineGeometry
public import TasepSchubert.Defs.Schubert
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nullstellensatz

/-!
# The matrix factor of the coordinate degeneration

The matrix variables are pairs of zero-based row and column indices; the remaining variables
form a disjoint alphabet with its chosen linear order. Group actions below are on points. The
vanishing ideal of a matrix orbit also defines its Zariski closure, and coordinate products are
formed by extending the matrix ideal and adding the prescribed coordinate variables.
-/

@[expose] public section

noncomputable section

namespace TasepSchubert.MatrixDegeneration

open AffineGeometry
open MvPolynomial (X aeval)
open Matrix (GeneralLinearGroup)
open scoped BigOperators

/-- The group of invertible lower triangular matrices in the specified coordinate order. -/
def lowerTriangular (α : Type*) [Fintype α] [LinearOrder α] :
    Subgroup (GeneralLinearGroup α ℂ) where
  carrier := {g | (g : Matrix α α ℂ).BlockTriangular (OrderDual.toDual : α → αᵒᵈ)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := Matrix.BlockTriangular.mul
  inv_mem' := by
    intro g hg
    let _ := Matrix.invertibleOfIsUnitDet (g : Matrix α α ℂ)
      (Matrix.GeneralLinearGroup.det g).isUnit
    change (↑(g⁻¹) : Matrix α α ℂ).BlockTriangular (OrderDual.toDual : α → αᵒᵈ)
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

/-- An entry strictly above the diagonal of a group element is zero. -/
theorem lowerTriangular_zero {α : Type*} [Fintype α] [LinearOrder α] (g : lowerTriangular α)
    {i j : α} (h : i < j) : (g.val : Matrix α α ℂ) i j = 0 :=
  g.property h

/-- Invertibility makes every diagonal coefficient of the triangular action nonzero. -/
theorem lowerTriangular_diag_ne_zero {α : Type*} [Fintype α] [LinearOrder α]
    (g : lowerTriangular α) (i : α) : (g.val : Matrix α α ℂ) i i ≠ 0 := by
  have h : (g.val : Matrix α α ℂ).IsLowerTriangular := g.property
  exact h.det_ne_zero_iff.mp (Matrix.GeneralLinearGroup.det g.val).ne_zero i

/-- The two lower triangular factors acting from the left and by transpose from the right. -/
abbrev TriangularPair (d : ℕ) := lowerTriangular (Fin d) × lowerTriangular (Fin d)

/-- The entries of a square matrix, used as polynomial variable indices. -/
abbrev MatrixEntry (d : ℕ) := Fin d × Fin d

/-- The distinguished matrix variables followed by all additional coordinate variables. -/
abbrev AmbientEntry (d : ℕ) (α : Type*) := MatrixEntry d ⊕ α

/-- The action on matrix points `(g, g') · M = g M (g')ᵀ`. -/
def actOnMatrix {d : ℕ} (g : TriangularPair d) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (g.1.val : Matrix (Fin d) (Fin d) ℂ) * M * (g.2.val : Matrix (Fin d) (Fin d) ℂ).transpose

/-- The left and transpose-right action is an action of the product group. -/
instance matrixMulAction (d : ℕ) : MulAction (TriangularPair d) (Matrix (Fin d) (Fin d) ℂ) where
  smul := actOnMatrix
  one_smul M := by
    change actOnMatrix 1 M = M
    simp [actOnMatrix]
  mul_smul g h M := by
    change actOnMatrix (g * h) M = actOnMatrix g (actOnMatrix h M)
    simp [actOnMatrix, Matrix.transpose_mul, mul_assoc]

/-- The product action on matrix and auxiliary coordinates. The homomorphism `ρ` is the linear
representation on the auxiliary space in the given ordered basis. Its images are invertible
lower triangular matrices: each output coordinate only uses itself and earlier inputs. -/
def actOnAmbient {d : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (ρ : TriangularPair d →* lowerTriangular α) (g : TriangularPair d)
    (v : AmbientEntry d α → ℂ) : AmbientEntry d α → ℂ :=
  Sum.elim (fun i ↦ actOnMatrix g (fun p k ↦ v (.inl (p, k))) i.1 i.2)
    (((ρ g).val : Matrix α α ℂ).mulVec fun a ↦ v (.inr a))

/-- The auxiliary representation and the matrix action together satisfy the action law. -/
theorem actOnAmbient_mul {d : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (ρ : TriangularPair d →* lowerTriangular α) (g h : TriangularPair d)
    (v : AmbientEntry d α → ℂ) : actOnAmbient ρ (g * h) v =
      actOnAmbient ρ g (actOnAmbient ρ h v) := by
  funext a
  cases a with
  | inl i =>
    let M : Matrix (Fin d) (Fin d) ℂ := fun p k ↦ v (.inl (p, k))
    exact congrArg (fun N : Matrix (Fin d) (Fin d) ℂ ↦ N i.1 i.2) (mul_smul g h M)
  | inr a =>
    simp [actOnAmbient, map_mul, Matrix.mulVec_mulVec]

/-- The identity acts trivially on all ambient coordinates. -/
theorem actOnAmbient_one {d : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (ρ : TriangularPair d →* lowerTriangular α) (v : AmbientEntry d α → ℂ) :
    actOnAmbient ρ 1 v = v := by
  funext a
  cases a with
  | inl i =>
    let M : Matrix (Fin d) (Fin d) ℂ := fun p k ↦ v (.inl (p, k))
    exact congrArg (fun N : Matrix (Fin d) (Fin d) ℂ ↦ N i.1 i.2)
      (one_smul (TriangularPair d) M)
  | inr a => simp [actOnAmbient]

/-- The reduced closed zero locus of `I` is preserved by the given product action. -/
def IsInvariant {d : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (ρ : TriangularPair d →* lowerTriangular α)
    (I : Ideal (MvPolynomial (AmbientEntry d α) ℂ)) :
    Prop :=
  ∀ g v, v ∈ MvPolynomial.zeroLocus ℂ I →
    actOnAmbient ρ g v ∈ MvPolynomial.zeroLocus ℂ I

/-- Each row has either no pivot or one pivot column; distinct pivot rows have distinct columns. -/
structure PartialPermutation (d : ℕ) where
  /-- The column of the pivot in row `i`, or `none` for an empty row. -/
  pivot : Fin d → Option (Fin d)
  /-- A column cannot be occupied in two different rows. -/
  pivot_injective : ∀ {i i' j}, pivot i = some j → pivot i' = some j → i = i'

/-- A permutation as a partial permutation, with no empty rows or columns. -/
def PartialPermutation.ofPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) : PartialPermutation d where
  pivot i := some (σ i)
  pivot_injective h h' := σ.injective (Option.some.inj (h.trans h'.symm))

/-- The `0`–`1` matrix with a `1` at `(i,j)` exactly when `pivot i = some j`. -/
def PartialPermutation.matrix {d : ℕ} (P : PartialPermutation d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ if P.pivot i = some j then 1 else 0

/-- The orbit of the partial permutation matrix in flattened matrix coordinates. -/
def matrixOrbit {d : ℕ} (P : PartialPermutation d) : Set (MatrixEntry d → ℂ) :=
  Set.range fun g : TriangularPair d ↦ fun i ↦ (g • P.matrix) i.1 i.2

/-- The ideal of the matrix Schubert variety, the Zariski closure of the matrix orbit. -/
def matrixSchubertIdeal {d : ℕ} (P : PartialPermutation d) :
    Ideal (MvPolynomial (MatrixEntry d) ℂ) := imageIdeal (matrixOrbit P)

/-- The ideal of the product of the closed subscheme `I` with the coordinate subspace cut out
by the vanishing of the additional coordinates in `Δ`. No radicals are taken here. -/
def coordinateProductIdeal {ι α K : Type*} [CommRing K] (I : Ideal (MvPolynomial ι K))
    (Δ : Finset α) : Ideal (MvPolynomial (ι ⊕ α) K) :=
  I.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
    Ideal.span ((fun a : α ↦ X (R := K) (Sum.inr a)) '' (Δ : Set α))

/-- The ideal of the coordinate product cuts out precisely the two indicated conditions on
points, with no additional equations on the undiscarded coordinates. -/
theorem mem_coordinateProduct_zeroLocus {ι α K : Type*} [Field K]
    (I : Ideal (MvPolynomial ι K)) (Δ : Finset α) (v : ι ⊕ α → K) :
    v ∈ MvPolynomial.zeroLocus K (coordinateProductIdeal I Δ) ↔
      v ∘ Sum.inl ∈ MvPolynomial.zeroLocus K I ∧ ∀ a ∈ Δ, v (.inr a) = 0 := by
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h
    refine ⟨fun q hq ↦ ?_, fun a ha ↦ ?_⟩
    · have hle : I.map (MvPolynomial.rename Sum.inl).toRingHom ≤ coordinateProductIdeal I Δ :=
        le_sup_left
      simpa only [MvPolynomial.aeval_rename] using
        h (MvPolynomial.rename Sum.inl q)
          (hle (Ideal.mem_map_of_mem (MvPolynomial.rename Sum.inl).toRingHom hq))
    · have hle : Ideal.span ((fun b : α ↦ X (R := K) (Sum.inr b)) '' (Δ : Set α)) ≤
          coordinateProductIdeal I Δ := le_sup_right
      simpa only [MvPolynomial.aeval_X] using
        h (X (.inr a)) (hle (Ideal.subset_span ⟨a, ha, rfl⟩))
  · rintro ⟨hI, hΔ⟩
    change coordinateProductIdeal I Δ ≤ RingHom.ker (aeval (R := K) v).toRingHom
    unfold coordinateProductIdeal
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro f hf
      change aeval v (MvPolynomial.rename Sum.inl f) = 0
      simpa only [MvPolynomial.aeval_rename] using hI f hf
    · rintro _ ⟨a, ha, rfl⟩
      change aeval v (X (.inr a)) = 0
      simpa only [MvPolynomial.aeval_X] using hΔ a ha

/-- The ideal of a matrix Schubert variety times a coordinate subspace. -/
def componentIdeal {d : ℕ} {α : Type*} (P : PartialPermutation d) (Δ : Finset α) :
    Ideal (MvPolynomial (AmbientEntry d α) ℂ) :=
  coordinateProductIdeal (matrixSchubertIdeal P) Δ

/-- Rank of the northwest rectangle through row `i` and column `j`, both inclusive. -/
def northwestRank {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℕ :=
  (M.submatrix (fun a : {a : Fin d // a ≤ i} ↦ a.val)
    (fun b : {b : Fin d // b ≤ j} ↦ b.val)).rank

/-- The rank-locus description with bounds given by the number of pivots in each northwest
rectangle of the partial permutation matrix. -/
def northwestRankLocus {d : ℕ} (P : PartialPermutation d) : Set (MatrixEntry d → ℂ) :=
  {v | ∀ i j, northwestRank (fun p k ↦ v (p, k)) i j ≤
    (Finset.univ.filter fun p : Fin d ↦ p ≤ i ∧ ∃ k ≤ j, P.pivot p = some k).card}

/-- The standard inclusion of the old rows or columns into the doubled matrix. -/
def doubledIndex {d : ℕ} : Fin d → Fin (d + d) := Fin.castLE (Nat.le_add_right _ _)

/-- The columns of the partial permutation that contain no pivot. -/
def PartialPermutation.emptyColumn {d : ℕ} (P : PartialPermutation d) (k : Fin d) : Prop :=
  ∀ i, P.pivot i ≠ some k

/-- Completion in the doubled square: retain old pivots, send the empty rows to the first new
columns in order, send the first new rows to the empty columns in order, and fix the remaining
new indices. The northwest old block is exactly the input partial permutation. -/
def IsCanonicalCompletion {d : ℕ} (P : PartialPermutation d) (σ : Equiv.Perm (Fin (d + d))) :
    Prop := by
  classical
  exact
    (∀ i j, σ (doubledIndex i) = doubledIndex j ↔ P.pivot i = some j) ∧
    (∀ i, P.pivot i = none → (σ (doubledIndex i)).val =
      d + (Finset.univ.filter fun p : Fin d ↦ p < i ∧ P.pivot p = none).card) ∧
    (∀ j, P.emptyColumn j → (σ.symm (doubledIndex j)).val =
      d + (Finset.univ.filter fun k : Fin d ↦ k < j ∧ P.emptyColumn k).card) ∧
    (∀ i : Fin (d + d), d + (Finset.univ.filter fun p : Fin d ↦ P.pivot p = none).card ≤
      i.val → σ i = i)

/-- Extension along the inclusion of the northwest matrix coordinates. On schemes this pulls
back along truncation to the northwest block. -/
def extendToDouble {d : ℕ} (I : Ideal (MvPolynomial (MatrixEntry d) ℂ)) :
    Ideal (MvPolynomial (MatrixEntry (d + d)) ℂ) :=
  I.map (MvPolynomial.rename (Prod.map doubledIndex doubledIndex)).toRingHom

/-- Northwest rank description of the orbit closure used in Section 5.3. -/
@[tasep_schubert "thm_ext_nw_rank"]
def MatrixSchubertRankInput : Prop :=
  ∀ {d : ℕ} (P : PartialPermutation d),
    MvPolynomial.zeroLocus ℂ (matrixSchubertIdeal P) = northwestRankLocus P

/-- The multidegree clause of Knutson–Miller, Theorem A, in the sign convention `x + u`.
Here a permutation has its `1` in row `i`, column `σ i`. -/
@[tasep_schubert "thm_ext_km"]
def KMMultidegreeInput : Prop :=
  ∀ {d : ℕ} (σ : Equiv.Perm (Fin d)),
    ∃ Q : MvPolynomial (MatrixBasis (d + 1)) ℤ,
      HasMatrixMultidegree (n := d + 1) Prod.fst Prod.snd
        (matrixSchubertIdeal (PartialPermutation.ofPerm σ)) Q ∧
      matrixBasisToWeightPoly Q = doubleSchubert σ

/-- The partial-permutation completion and its scheme-theoretic pullback identity, as used
in Section 5.3 to reduce to the permutation version of Knutson–Miller. -/
def MatrixSchubertCompletionStatement : Prop :=
  ∀ {d : ℕ} (P : PartialPermutation d),
    ∃ σ : Equiv.Perm (Fin (d + d)), IsCanonicalCompletion P σ ∧
      matrixSchubertIdeal (PartialPermutation.ofPerm σ) = extendToDouble (matrixSchubertIdeal P)

/-- The multidegree is unchanged in an equivariant flat degeneration
(Knutson–Miller; Miller–Sturmfels). This statement uses the Hilbert-series multidegree,
so it is restricted to the nonnegative and nonzero weights for which that API is defined. -/
@[tasep_schubert "thm_ext_flat_mdeg"]
def FlatMultidegreeInput : Prop :=
  ∀ {ι χ : Type*} [Fintype ι] (w : ι → χ →₀ ℕ), (∀ i, w i ≠ 0) →
    ∀ (L : Ideal (MvPolynomial ι (Polynomial ℂ))) (P : MvPolynomial χ ℤ),
      IsTorusInvariant w L →
      Module.Flat (Polynomial ℂ) (MvPolynomial ι (Polynomial ℂ) ⧸ L) →
      (∀ t : ℂ, t ≠ 0 →
        ∃ e : (MvPolynomial ι ℂ ⧸ fiberIdeal L t) ≃ₐ[ℂ]
            (MvPolynomial ι ℂ ⧸ fiberIdeal L 1),
          ∀ a, (coordinatePiece w (fiberIdeal L t) a).map e.toLinearMap =
            coordinatePiece w (fiberIdeal L 1) a) →
      (HasPositiveMultidegree w (fiberIdeal L 0) P ↔ HasPositiveMultidegree w (fiberIdeal L 1) P)

/-- The product with a coordinate subspace multiplies the multidegree by the product
of the weights of the additional coordinates set equal to zero. -/
@[tasep_schubert "thm_ext_coordinate_product"]
def CoordinateProductMultidegreeInput : Prop :=
  ∀ {ι α χ : Type*} [Fintype ι] [Fintype α] (w : ι ⊕ α → χ →₀ ℕ)
    (I : Ideal (MvPolynomial ι ℂ)) (Δ : Finset α) (P : MvPolynomial χ ℤ),
    (∀ a, w (.inr a) ≠ 0) → HasPositiveMultidegree (w ∘ Sum.inl) I P →
    HasPositiveMultidegree w (coordinateProductIdeal I Δ)
      (P * ∏ a ∈ Δ, characterForm (integralWeight (w (.inr a))))

/-- The top-dimensional fundamental cycle computes the multidegree
(Knutson–Miller; Miller–Sturmfels). The coefficients are the positive lengths at the generic
points of those components, not the number of components or their degrees. -/
@[tasep_schubert "thm_ext_component_sum"]
def MultidegreeAdditivityInput : Prop :=
  ∀ {ι χ : Type*} [Fintype ι] (w : ι → χ →₀ ℕ)
    (I : Ideal (MvPolynomial ι ℂ)) (P : MvPolynomial χ ℤ),
    HasPositiveMultidegree w I P →
    ∃ (S : Finset (Ideal (MvPolynomial ι ℂ))) (D : (p : S) → MvPolynomial χ ℤ)
      (m : (p : S) → ℕ),
      ∃ hS : ∀ p, p ∈ S ↔ p ∈ topComponents I,
        (∀ p : S, HasPositiveMultidegree w p.val (D p) ∧ 0 < m p ∧
          (m p : ℕ∞) = genericMultiplicity I p.val ((hS p.val).mp p.property).1) ∧
        P = ∑ p ∈ S.attach, m p • D p

end TasepSchubert.MatrixDegeneration
