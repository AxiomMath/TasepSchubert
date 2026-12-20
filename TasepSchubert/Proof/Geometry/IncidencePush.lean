/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.MatrixResidue
public import TasepSchubert.Proof.Geometry.IncidenceRoots
import TasepSchubert.Proof.Chow.CommutingEvaluation
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Pushing the incidence product down the tower

Expand the top-class product by move exponents. The proper projection formula moves its
row coefficients outside the pushforward. Each remaining monomial has the moment specified
by Lemma 4.2, giving the two-alphabet residue on the base.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge MvPolynomial AffineGeometry
open Stacks.Chow (fieldChowSituation)

private theorem map_rename_to_eval {r : ℕ} {σ : Type*} {S : Scheme} [IsNoetherian S]
    (φ : MvPolynomial σ ℤ →+* AddMonoid.End (Chow.Group S)) (f : Fin r → σ)
    (P : MvPolynomial (Fin r) ℤ) : φ (rename f P) = evalOperators (fun i => φ (X (f i))) P := by
  have h (i j : Fin r) : Commute (φ (X (f i))) (φ (X (f j))) := (Commute.all _ _).map φ
  rw [← commutingEval_eq_evalOperators _ h]
  change (φ.comp (rename f).toRingHom) P = _
  apply DFunLike.congr_fun _ P
  apply MvPolynomial.ringHom_ext
  · intro z; simp
  · intro i; simp

/-- Extend a projection formula for the row roots to every polynomial in those roots. -/
theorem push_row_coefficients {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι : Type*}
    (u : MvPolynomial ι ℤ →+* AddMonoid.End A) (v : MvPolynomial ι ℤ →+* AddMonoid.End B)
    (p : A →+ B) (h : ∀ i a, p (u (X i) a) = v (X i) (p a))
    (q : MvPolynomial ι ℤ) (a : A) : p (u q a) = v q (p a) := by
  induction q using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [show C c = (c : MvPolynomial ι ℤ) by simp, map_intCast, map_intCast]
    simp
  | add q q' hq hq' =>
    rw [map_add, map_add]
    change p (u q a + u q' a) = v q (p a) + v q' (p a)
    rw [map_add, hq, hq']
  | mul_X q i ih =>
    rw [map_mul, map_mul]
    exact (ih _).trans (congrArg (v q) (h i a))

private theorem eval_sum {S : Scheme} [IsNoetherian S] {ι : Type*} (t : Finset ι)
    (f : ι → AddMonoid.End (Chow.Group S)) (a : Chow.Group S) :
    (∑ i ∈ t, f i) a = ∑ i ∈ t, f i a := AddMonoidHom.finsetSum_apply ..

/-- The operator obtained by evaluating the finite residue is the proper pushforward of
the evaluated product of the row factors, for every class on the base. -/
theorem push_rowProduct_eq_matrixResidue {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    {S Y : Scheme} [IsNoetherian S] [IsNoetherian Y]
    (u : MvPolynomial (Fin m) (MvPolynomial (Fin (n - 1)) ℤ) →+* AddMonoid.End (Chow.Group Y))
    (v : MvPolynomial (MatrixBasis n) ℤ →+* AddMonoid.End (Chow.Group S))
    (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S)
    (hr : ∀ i a, push (u (C (X i)) a) = v (X (.inl i)) (push a))
    (hm : ∀ a ξ, push (orderedPowers (fun j => u (X j)) a (pull ξ)) =
      evalOperators (fun i => v (X (.inr i))) (towerResidue A hA a) ξ)
    (ξ : Chow.Group S) :
    push (u (finiteRowProduct A) (pull ξ)) = v (matrixResidue A hA) ξ := by
  classical
  let P := finiteRowProduct A
  have hrow (q : MvPolynomial (Fin (n - 1)) ℤ) (a : Chow.Group Y) :
      push (u (C q) a) = v (rename Sum.inl q) (push a) := by
    apply push_row_coefficients (u.comp C) (v.comp (rename Sum.inl).toRingHom) push _ q a
    intro i a
    simpa using hr i a
  change push (u P (pull ξ)) = _
  conv_lhs => rw [as_sum P, map_sum, eval_sum, map_sum]
  rw [matrixResidue, map_sum, eval_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_monomial_eq_orderedPowers, map_mul]
  change push (u (C (P.coeff a)) (orderedPowers (fun j => u (X j)) a (pull ξ))) =
    v (rename Sum.inl (P.coeff a)) (v (rename Sum.inr (towerResidue A hA a)) ξ)
  rw [hrow, hm, map_rename_to_eval v Sum.inr]

/-- The pushforward in the original paper subscripts, with the geometric row, base-column
and move roots specified by their operator evaluations. -/
theorem push_B_eq_matrixResidue {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    {S Y : Scheme} [IsNoetherian S] [IsNoetherian Y]
    (u : MovePolynomial m →+* AddMonoid.End (Chow.Group Y))
    (v : MvPolynomial (MatrixBasis n) ℤ →+* AddMonoid.End (Chow.Group S))
    (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S)
    (hr : ∀ (i : Fin (n - 1)) a, push (u (C (xVar (i.val + 1))) a) = v (X (.inl i)) (push a))
    (hm : ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
      push (g.sum fun a b => orderedPowers (fun j => u (X j)) a (pull b)) =
        g.sum fun a b => evalOperators (fun i => v (X (.inr i))) (towerResidue A hA a) b)
    (ξ : Chow.Group S) : push (u (B n A.b) (pull ξ)) = v (matrixResidue A hA) ξ := by
  rw [← map_finiteRowProduct A]
  apply push_rowProduct_eq_matrixResidue A hA (u.comp _) v pull push
  · intro i a
    simpa using hr i a
  · intro a b
    have h := hm (Finsupp.single a b)
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
    simpa using h

end TasepSchubert.Geometry
