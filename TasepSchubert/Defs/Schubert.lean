/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr

public import TasepSchubert.Definitions
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# Schubert polynomials and positive expansions

Facts about divided differences and double Schubert polynomials, and the positivity notions for
the summands of the Kim–Williams formula. The two alphabets use the literal subscripts
`Sum.inl p` for `x_p` and `Sum.inr k` for `u_k`; index zero in either alphabet is unused.
Position `i : Fin N` has subscript `i.val + 1`, and the double Schubert convention is
`𝔖_σ(x; -u)`, not `𝔖_σ(x; u)`.
-/

public section

open scoped BigOperators

open MvPolynomial

namespace TasepSchubert

/-- Multiplying the monomial formula by the variable difference recovers its numerator. -/
private theorem mul_dividedDifferenceMonomial {ι : Type*} [DecidableEq ι]
    {R : Type*} [CommRing R] {a b : ι} (hab : a ≠ b) (d : ι →₀ ℕ) (c : R) :
    (X a - X b) * dividedDifferenceMonomial a b d c =
      monomial d c - rename (Equiv.swap a b) (monomial d c) := by
  let r := monomial ((d.erase a).erase b) c
  have hr : rename (Equiv.swap a b) r = r := by
    simp only [r, rename_monomial]
    apply congrArg (fun e => monomial e c)
    refine (Finsupp.mapDomain_congr (g := id) rfl ?_).trans Finsupp.mapDomain_id
    -- Compare on the support of the part of the monomial free of both variables.
    intro j hj
    simp only [Finsupp.support_erase, Finset.mem_erase] at hj
    exact Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.1
  have hd : (d.erase a).erase b + Finsupp.single b (d b) + Finsupp.single a (d a) = d := by
    rw [← Finsupp.erase_ne (f := d) hab.symm, Finsupp.erase_add_single, Finsupp.erase_add_single]
  have hm : monomial d c = r * X b ^ d b * X a ^ d a := by
    conv_lhs => rw [← hd]
    simp only [monomial_add_single, r]
  rw [hm]
  simp only [map_mul, map_pow, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, hr]
  change (X a - X b) *
      (r * (powerDifference (X a) (X b) (d a) * X b ^ d b -
        X b ^ d a * powerDifference (X a) (X b) (d b))) =
    r * X b ^ d b * X a ^ d a - r * X a ^ d b * X b ^ d a
  calc
    _ = r * (((X a - X b) * powerDifference (X a) (X b) (d a)) * X b ^ d b -
        X b ^ d a * ((X a - X b) * powerDifference (X a) (X b) (d b))) := by ring
    _ = _ := by
      have hcomm : Commute (X a : MvPolynomial ι R) (X b) := Commute.all _ _
      simp only [powerDifference, hcomm.mul_geom_sum₂]
      ring

/-- The defining quotient identity for the divided difference at distinct variables. -/
theorem mul_dividedDifference {ι : Type*} [DecidableEq ι]
    {R : Type*} [CommRing R] {a b : ι} (hab : a ≠ b) (f : MvPolynomial ι R) :
    (X a - X b) * dividedDifference a b f = f - rename (Equiv.swap a b) f := by
  rw [dividedDifference, Finset.mul_sum]
  simp_rw [mul_dividedDifferenceMonomial hab]
  rw [Finset.sum_sub_distrib, ← map_sum, support_sum_monomial_coeff]

/-- The staircase indices are exactly the positive pairs with sum at most `n`. -/
theorem mem_schubertRatePairs {n p k : ℕ} :
    (p, k) ∈ schubertRatePairs n ↔ 0 < p ∧ 0 < k ∧ p + k ≤ n := by
  simp only [schubertRatePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The double Schubert polynomial of the longest permutation is the staircase product. -/
theorem doubleSchubert_longest (N : ℕ) :
    doubleSchubert (Fin.revPerm : Equiv.Perm (Fin N)) = doubleSchubertLongest N := by
  cases N with
  | zero => rfl
  | succ n => rw [doubleSchubert, doubleSchubertSucc, dite_eq_left rfl]

/-- The recursion applies the divided difference at the first adjacent ascent of `σ`. -/
theorem doubleSchubert_first_ascent {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} {i : Fin n}
    (hi : σ i.castSucc < σ i.succ) (hmin : ∀ j < i, ¬ σ j.castSucc < σ j.succ) :
    doubleSchubert σ = dividedDifferenceX (i.val + 1)
      (doubleSchubert (σ * Equiv.swap i.castSucc i.succ)) := by
  have hσ : σ ≠ Fin.revPerm := by
    rintro rfl
    exact (Fin.rev_strictAnti (Fin.castSucc_lt_succ_iff.mpr le_rfl)).not_gt hi
  simp only [doubleSchubert]
  conv_lhs => rw [doubleSchubertSucc, dite_eq_right hσ]
  have key : ∀ h, Fin.find (fun k : Fin n => σ k.castSucc < σ k.succ) h = i :=
    fun h => (Fin.find_eq_iff h).mpr ⟨hi, hmin⟩
  simp only [key]

/-- The product of the jump rates `jumpRate p k` over the pairs `(p, k)` in
`schubertRatePairs n`, each raised to the power `e (p, k)`. -/
@[expose] noncomputable def schubertRateProduct (n : ℕ)
    (e : ↥(schubertRatePairs n) → ℕ) : WeightPoly :=
  ∏ pk : ↥(schubertRatePairs n), jumpRate pk.val.1 pk.val.2 ^ e pk

/-- The polynomial `f` has a stable nonnegative expansion in the products
`doubleSchubert σ * schubertRateProduct n e`, where `doubleSchubert σ` satisfies
`UsesSchubertVariables n`, and `σ = 1` is allowed only when `allowIdentity` holds. -/
@[expose] def DoubleSchubertRatePositive (n : ℕ) (allowIdentity : Prop) (f : WeightPoly) : Prop :=
  StableNonnegativeExpansion
    (fun N => {σ : Equiv.Perm (Fin N) //
      UsesSchubertVariables n (doubleSchubert σ) ∧ (allowIdentity ∨ σ ≠ 1)} ×
      (↥(schubertRatePairs n) → ℕ))
    (fun _ t => doubleSchubert t.1.val * schubertRateProduct n t.2) f

end TasepSchubert
