/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.AffineGeometry
public import TasepSchubert.Proof.Tower.Residue
public import TasepSchubert.Proof.Birational.Canonical
import TasepSchubert.Proof.Chow.CommutingEvaluation
import TasepSchubert.Proof.Exchange.AllRanks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The matrix character polynomial calculated by the tower

Use the finite row alphabet for the coefficients of the top Chern product and the finite
column alphabet for the value of each tower moment. Relabeling these two alphabets gives
exactly the stationary coefficient formula. This calculation does not identify an image
cycle or assume that its multidegree has already been computed.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AffineGeometry MvPolynomial

variable {n m : ℕ} (A : ExtractionData n m)

/-- The top-class product `B` with its row characters in the finite matrix alphabet. -/
def finiteRowProduct : MvPolynomial (Fin m) (MvPolynomial (Fin (n - 1)) ℤ) :=
  ∏ j : Fin m, ∏ p : Fin (n - 1 - A.d j),
    (C (X (p.castLE (Nat.sub_le ..))) + X j)

/-- The bounded-alphabet polynomial in the mixed-space class calculation: weight the row
coefficients of `B` by the universal moments in the independent column characters. -/
def matrixResidue (hA : A.Valid) : MvPolynomial (MatrixBasis n) ℤ :=
  ∑ a ∈ (finiteRowProduct A).support,
    rename Sum.inl ((finiteRowProduct A).coeff a) * rename Sum.inr (Chow.towerResidue A hA a)

/-- Restoring literal paper subscripts in the top Chern product recovers `B`. -/
theorem map_finiteRowProduct :
    MvPolynomial.map (eval₂Hom C (fun p : Fin (n - 1) => xVar (p.val + 1)))
      (finiteRowProduct A) = B n A.b := by
  unfold finiteRowProduct B
  dsimp only
  simp only [map_prod, map_add, map_C, map_X, eval₂Hom_X', Fin.val_castLE]
  exact Finset.prod_congr rfl fun j _ => Fin.prod_univ_eq_prod_range
    (fun p => C (xVar (p + 1)) + (X j : MovePolynomial m)) _

private theorem embed_row (p : MvPolynomial (Fin (n - 1)) ℤ) :
    matrixBasisToWeightPoly (n := n) (rename Sum.inl p) =
      eval₂Hom C (fun i => xVar (i.val + 1)) p := by
  change ((matrixBasisToWeightPoly (n := n)).comp (rename Sum.inl)) p = _
  apply DFunLike.congr_fun
    (f := ((matrixBasisToWeightPoly (n := n)).comp (rename Sum.inl)).toRingHom)
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp [matrixBasisToWeightPoly]; rfl

private theorem embed_col (p : MvPolynomial (Fin (n - 1)) ℤ) :
    matrixBasisToWeightPoly (n := n) (rename Sum.inr p) =
      eval₂Hom C (fun i => uVar (i.val + 1)) p := by
  change ((matrixBasisToWeightPoly (n := n)).comp (rename Sum.inr)) p = _
  apply DFunLike.congr_fun
    (f := ((matrixBasisToWeightPoly (n := n)).comp (rename Sum.inr)).toRingHom)
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp [matrixBasisToWeightPoly]; rfl

/-- Reading the finite matrix polynomial in the two displayed alphabets gives the residue
of `D B` from Section 3. -/
theorem matrixBasisToWeightPoly_matrixResidue (hA : A.Valid) :
    matrixBasisToWeightPoly (matrixResidue A hA) = residue A.b (D A.b * B n A.b) := by
  rw [matrixResidue, map_sum, ← map_finiteRowProduct A]
  conv_rhs => rw [as_sum (finiteRowProduct A), map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, embed_row, embed_col, map_monomial, Tower.residue_D_monomial A hA]

/-- The stationary weight is the removed rate factor times the finite matrix polynomial. -/
theorem weight_eq_eta_mul_matrixResidue (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    ψ w = eta w * matrixBasisToWeightPoly
      (matrixResidue (extractionData w) (Birational.canonical_valid hn w)) := by
  obtain ⟨F, he, hf, -⟩ := prop_formula hn ψ hψ w hw
  rw [he, hf, matrixBasisToWeightPoly_matrixResidue]
  rfl

open AlgebraicGeometry CategoryTheory Chow

/-- Evaluating the finite matrix polynomial on Chow homology is the sum of the tower moments
applied to their row-coefficient classes. The class itself need not be a product of roots. -/
theorem eval_matrixResidue (hA : A.Valid) {S : Scheme} [IsNoetherian S] {r : ℕ}
    (e : MatrixBasis n ≃ Fin r) (h : Fin r → AddMonoid.End (Chow.Group S))
    (hc : ∀ i j, Commute (h i) (h j)) (ξ : Chow.Group S) :
    evalOperators h (rename e (matrixResidue A hA)) ξ =
      ∑ a ∈ (finiteRowProduct A).support,
        evalOperators (fun i => h (e (.inr i))) (towerResidue A hA a)
          (evalOperators (fun i => h (e (.inl i))) ((finiteRowProduct A).coeff a) ξ) := by
  classical
  have ev (f : (Fin m →₀ ℕ) → AddMonoid.End (Chow.Group S)) :
      (∑ a ∈ (finiteRowProduct A).support, f a) ξ =
        ∑ a ∈ (finiteRowProduct A).support, f a ξ := AddMonoidHom.finsetSum_apply ..
  rw [← commutingEval_eq_evalOperators h hc, commutingEval_rename, matrixResidue, map_sum, ev]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, map_mul]
  change commutingEval (h ∘ e) _ (rename Sum.inr _)
    (commutingEval (h ∘ e) _ (rename Sum.inl _) ξ) = _
  simp only [commutingEval_rename, commutingEval_eq_evalOperators, Function.comp_def]

/-- The matrix polynomial calculation on a tower whose monomial pushforward is
as in Lemma 4.2. This does not assert that the left side is a matrix-image fundamental class. -/
theorem push_finiteRowProduct (hA : A.Valid) {S Y : Scheme} [IsNoetherian S] [IsNoetherian Y]
    {r : ℕ} (e : MatrixBasis n ≃ Fin r) (h : Fin r → AddMonoid.End (Chow.Group S))
    (hc : ∀ i j, Commute (h i) (h j)) (z : Fin m → AddMonoid.End (Chow.Group Y))
    (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S)
    (hm : ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
      push (g.sum fun a ξ => orderedPowers z a (pull ξ)) =
        g.sum fun a ξ => evalOperators (fun i => h (e (.inr i))) (towerResidue A hA a) ξ)
    (ξ : Chow.Group S) :
    push (∑ a ∈ (finiteRowProduct A).support, orderedPowers z a (pull
      (evalOperators (fun i => h (e (.inl i))) ((finiteRowProduct A).coeff a) ξ))) =
      evalOperators h (rename e (matrixResidue A hA)) ξ := by
  rw [map_sum, eval_matrixResidue A hA e h hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  let b := evalOperators (fun i => h (e (.inl i))) ((finiteRowProduct A).coeff a) ξ
  have heq := hm (Finsupp.single a b)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at heq
  exact heq

end TasepSchubert.Geometry
