/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
public import TasepSchubert.Defs.Residue
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# From tower moments to the simultaneous residue

The tower formula uses a universal moment in `n - 1` independent base roots. In the
weight ring, substitution of the second alphabet gives the coefficient functional of
Section 3. The argument applies to every polynomial in the move variables, including `B`.
-/

public section

namespace TasepSchubert.Tower

open MvPolynomial
open scoped BigOperators

/-- Substitution into a complete-homogeneous residue weight commutes with taking the weight. -/
theorem map_residuePower {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (b : ℕ) (u : Fin (b + 1) → R) (k : ℕ) :
    f (residuePower b u k) = residuePower b (f ∘ u) k := by
  by_cases h : b ≤ k
  · rw [residuePower_of_le _ h, residuePower_of_le _ h,
      ← MvPolynomial.map_hsymm (σ := Fin (b + 1)) (f := f), MvPolynomial.eval_map,
      MvPolynomial.eval₂_comp]
  · simp [residuePower, h]

/-- Evaluation of the universal tower moment on a single move monomial. The coefficient of
that monomial can itself depend on both alphabets. -/
theorem residue_D_monomial {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    (a : Fin m →₀ ℕ) (s : WeightPoly) :
    residue A.b (D A.b * monomial a s) =
      s * eval₂Hom C (fun k : Fin (n - 1) => uVar (k.val + 1))
        (Chow.towerResidue A hA a) := by
  classical
  let d : MvPolynomial (Fin m) ℤ := MvPolynomial.map constantCoeff (D A.b)
  let f : MvPolynomial (Fin (n - 1)) ℤ →+* WeightPoly :=
    eval₂Hom C (fun k => uVar (k.val + 1))
  have hd : MvPolynomial.map (C : ℤ →+* WeightPoly) d = D A.b := by
    simp [d, D]
  change _ = s * f (∑ v ∈ d.support, _)
  conv_lhs => rw [← hd, as_sum d, map_sum, Finset.sum_mul, map_sum]
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [map_monomial, monomial_mul_monomial, residue_monomial, map_mul, map_prod,
    Finsupp.add_apply]
  have h (j : Fin m) :
      f (residuePower (A.b j)
        (fun k => X (⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩ : Fin (n - 1)))
        (a j + v j)) = residuePower (A.b j) (fun k => uVar (k.val + 1)) (v j + a j) := by
    rw [map_residuePower, add_comm (a j)]
    congr 1
    funext k
    simp [f]
  simp only [h, f, eval₂Hom_C]
  ac_rfl

/-- The entire residue of `D * g` is obtained by applying the universal tower moments to
individual monomials of `g`. Thus the polynomial formula uses no ring structure on Chow groups. -/
theorem residue_D_mul {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    (g : MovePolynomial m) :
    residue A.b (D A.b * g) = ∑ a ∈ g.support,
      g.coeff a * eval₂Hom C (fun k : Fin (n - 1) => uVar (k.val + 1))
        (Chow.towerResidue A hA a) := by
  classical
  conv_lhs => arg 2; rhs; rw [as_sum g]
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => residue_D_monomial A hA a (g.coeff a)

end TasepSchubert.Tower
