/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Defs.CombinatorialInputs
import TasepSchubert.Proof.DominantSchubert
import TasepSchubert.Proof.StationaryProperties
import TasepSchubert.Proof.Maximality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Restoring the one-alphabet rate factor preserves Schubert positivity

The prefix monomial `x₁ ⋯ xᵣ` is the ordinary Schubert polynomial of the cyclic permutation
`23⋯(r+1)1`. Multiplication by the specialized rate factor is consequently a composition of
positive multipliers. This is the last algebraic step of Theorem 2.5; it does not assert that
the reduced marked coefficients are effective.
-/

public section

namespace TasepSchubert.Tower

open scoped BigOperators

/-- Stable Schubert expansions may be added after passing both summands to a common stage. -/
private theorem positive_add {f g : WeightPoly} (hf : SchubertPositive f)
    (hg : SchubertPositive g) : SchubertPositive (f + g) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M N, fun L hL => ?_⟩
  obtain ⟨i, s, c, hs⟩ := hM L ((le_max_left ..).trans hL)
  obtain ⟨j, t, d, ht⟩ := hN L ((le_max_right ..).trans hL)
  refine ⟨i + j, Fin.append s t, Fin.append c d, ?_⟩
  simp only [hs, ht, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The additive monoid of polynomials with a stable positive Schubert expansion. -/
private def positives : AddSubmonoid WeightPoly where
  carrier := {f | SchubertPositive f}
  zero_mem' := ⟨0, fun _ _ => ⟨0, Fin.elim0, Fin.elim0, (Finset.sum_empty).symm⟩⟩
  add_mem' := positive_add

/-- The multipliers preserving stable Schubert positivity form a multiplicative monoid. -/
private def multipliers : Submonoid WeightPoly where
  carrier := {p | ∀ f ∈ positives, p * f ∈ positives}
  one_mem' f hf := by simpa using hf
  mul_mem' {p q} hp hq f hf := by rw [mul_assoc]; exact hp _ (hq f hf)

/-- Positivity of the Schubert structure constants gives positivity on arbitrary finite
positive expansions, not just on single Schubert polynomials. -/
private theorem schubert_mem_multipliers (hmul : SchubertProductInput) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) : schubertX σ ∈ multipliers := by
  rintro f ⟨M, hM⟩
  obtain ⟨m, t, c, hf⟩ := hM M le_rfl
  rw [hf, Finset.mul_sum]
  apply positives.sum_mem
  intro i _
  rw [mul_smul_comm]
  exact positives.nsmul_mem (hmul σ (t i)) _

/-- All entries of the cyclic permutation have Lehmer code one, except the final zero. -/
private theorem finRotate_code (r : ℕ) (i : Fin (r + 1)) :
    schubertLehmerCode (finRotate (r + 1)) i = if i = Fin.last r then 0 else 1 := by
  classical
  unfold schubertLehmerCode
  by_cases h : i = Fin.last r
  · subst i
    simp
  · rw [ite_eq_right h]
    have he : (Finset.univ.filter fun j : Fin (r + 1) =>
        i < j ∧ finRotate (r + 1) j < finRotate (r + 1) i) = {Fin.last r} := by
      ext j
      have hi : i.val < r := Fin.lt_last_iff_ne_last.mpr h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.lt_def, coe_finRotate, ite_eq_right h]
      by_cases hj : j = Fin.last r <;> simp [hj] <;> omega
    rw [he, Finset.card_singleton]

/-- The prefix monomial is the Schubert polynomial of the dominant cyclic permutation. -/
theorem schubertX_rotate_eq_prefix (r : ℕ) :
    schubertX (finRotate (r + 1)) = ∏ p ∈ Finset.Icc 1 r, xVar p := by
  have ha : Antitone (schubertLehmerCode (finRotate (r + 1))) := by
    intro i j hij
    simp only [finRotate_code]
    by_cases hi : i = Fin.last r
    · have hj : j = Fin.last r := le_antisymm (Fin.le_last j) (hi ▸ hij)
      simp [hi, hj]
    · by_cases hj : j = Fin.last r <;> simp [hj, hi]
  rw [schubertX, doubleSchubert_dominant _ ha, map_prod, Fin.prod_univ_castSucc]
  simp only [finRotate_code, Fin.castSucc_ne_last, ite_false, ite_true, Finset.range_zero,
    Finset.prod_empty, map_one, mul_one, Finset.prod_range_one, specializeUZero_jumpRate,
    Fin.val_castSucc]
  rw [Fin.prod_univ_eq_prod_range (fun i => xVar (i + 1))]
  refine Finset.prod_nbij' (fun i : ℕ => i + 1) (fun p : ℕ => p - 1) ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
  all_goals omega

/-- The specialized rate factor preserves Schubert positivity, using only the ordinary
Schubert structure constants as external input. -/
theorem specializeUZero_eta_mul_positive (hmul : SchubertProductInput)
    {n : ℕ} (w : Equiv.Perm (Fin n))
    {f : WeightPoly} (hf : SchubertPositive f) :
    SchubertPositive (specializeUZero (eta w) * f) := by
  have h : specializeUZero (eta w) ∈ multipliers := by
    rw [specializeUZero_eta]
    apply multipliers.prod_mem
    intro r _
    apply multipliers.pow_mem
    rw [← schubertX_rotate_eq_prefix r]
    exact schubert_mem_multipliers hmul _
  exact h f hf

end TasepSchubert.Tower
