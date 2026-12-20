/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Evaluating polynomials in commuting Chow operators

The target ring of endomorphisms need not be commutative. Each commuting family of roots
generates a commutative subring, and the ordinary polynomial evaluation there, followed by
inclusion, agrees with the ordered-monomial convention in the tower statement.
-/

public noncomputable section

namespace TasepSchubert.Chow

open MvPolynomial AlgebraicGeometry
open scoped IsMulCommutative

/-- Evaluate integer polynomials at commuting elements of a not necessarily commutative ring. -/
def commutingEval {σ R : Type*} [Ring R] (z : σ → R) (hz : ∀ i j, Commute (z i) (z j)) :
    MvPolynomial σ ℤ →+* R :=
  let S := Subring.closure (Set.range z)
  letI : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hz i j)
  S.subtype.comp (eval₂Hom (Int.castRingHom S)
    fun i => ⟨z i, Subring.subset_closure ⟨i, rfl⟩⟩)

/-- The evaluation in the generated subring sends each variable to its specified value. -/
@[simp] theorem commutingEval_X {σ R : Type*} [Ring R] (z : σ → R)
    (hz : ∀ i j, Commute (z i) (z j)) (i : σ) : commutingEval z hz (X i) = z i := by
  simp [commutingEval]

/-- Renaming variables before evaluation amounts to restricting the family of operators. -/
theorem commutingEval_rename {σ τ R : Type*} [Ring R] (z : τ → R)
    (hz : ∀ i j, Commute (z i) (z j)) (f : σ → τ) (p : MvPolynomial σ ℤ) :
    commutingEval z hz (rename f p) = commutingEval (z ∘ f) (fun i j => hz (f i) (f j)) p := by
  change ((commutingEval z hz).comp (rename f).toRingHom) p = _
  apply DFunLike.congr_fun _ p
  apply MvPolynomial.ringHom_ext <;> simp [Function.comp_def]

/-- A ring homomorphism evaluates a polynomial monomial by multiplying the images of its
variable powers in order. -/
theorem map_monomial_eq_orderedPowers {m : ℕ} {R S : Type*} [Semiring R] [CommSemiring S]
    (φ : MvPolynomial (Fin m) S →+* R) (a : Fin m →₀ ℕ) (c : S) :
    φ (monomial a c) = φ (C c) * orderedPowers (fun i => φ (X i)) a := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Fin.prod_ofFn, map_mul, map_list_prod]
  simp [orderedPowers, Function.comp_def]

/-- In the finite root alphabet, evaluation by the ring homomorphism is exactly the
coefficient sum of ordered endomorphism powers used in Lemma 4.2. -/
theorem commutingEval_eq_evalOperators {X : Scheme} [IsNoetherian X] {m : ℕ}
    (u : Fin m → AddMonoid.End (Group X)) (h : ∀ i j, Commute (u i) (u j))
    (P : MvPolynomial (Fin m) ℤ) : commutingEval u h P = evalOperators u P := by
  conv_lhs => rw [as_sum P]
  rw [map_sum, evalOperators]
  simp [map_monomial_eq_orderedPowers, zsmul_eq_mul]

/-- Joint evaluation of flag variables with polynomial coefficients in base variables. The
single family `u` includes both alphabets, so the commutations between them are required too. -/
def jointEval {σ τ R : Type*} [Ring R] (u : σ ⊕ τ → R) (h : ∀ i j, Commute (u i) (u j)) :
    MvPolynomial σ (MvPolynomial τ ℤ) →+* R :=
  (commutingEval u h).comp (sumAlgEquiv ℤ σ τ).symm.toRingHom

/-- Joint evaluation sends an outer variable to its flag operator. -/
@[simp] theorem jointEval_X {σ τ R : Type*} [Ring R] (u : σ ⊕ τ → R)
    (h : ∀ i j, Commute (u i) (u j)) (i : σ) : jointEval u h (X i) = u (.inl i) := by
  simp [jointEval]

/-- Evaluating an outer constant only uses the base operators. -/
@[simp] theorem jointEval_C {σ τ R : Type*} [Ring R] (u : σ ⊕ τ → R)
    (h : ∀ i j, Commute (u i) (u j)) (P : MvPolynomial τ ℤ) :
    jointEval u h (C P) = commutingEval (u ∘ Sum.inr) (fun i j => h (.inr i) (.inr j)) P := by
  change ((jointEval u h).comp C) P = _
  apply DFunLike.congr_fun _ P
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro i
    simp [jointEval, Function.comp_def]

end TasepSchubert.Chow
