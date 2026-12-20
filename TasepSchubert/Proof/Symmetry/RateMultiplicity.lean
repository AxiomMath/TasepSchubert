/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.RingTheory.Multiplicity
public import TasepSchubert.Definitions
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TasepSchubert.Proof.Encoding

/-!
# Reading multiplicities from the maximal jump-rate factor

A jump rate is prime, and distinct pairs give nonassociate rates. Thus counting the occurrences
of one rate in the defining product for `eta` reads off its actual polynomial multiplicity.
This allows a symmetry of the stationary polynomials to be used without computing the cyclic
sets of a reversed word.
-/

public section

namespace TasepSchubert

open MvPolynomial Finset

/-- A jump rate is prime: it is monic linear in the first variable, and its other term
is independent of that variable. -/
theorem jumpRate_prime (p k : ℕ) : Prime (jumpRate p k) := by
  apply Irreducible.prime
  simpa only [one_mul, jumpRate, xVar, uVar] using
    irreducible_mul_X_add (1 : WeightPoly) (X (.inr k)) (.inl p)
      one_ne_zero (by simp) (by simp) isRelPrime_one_left

/-- Different pairs of subscripts give different prime divisors. Set the two variables
of the first rate to zero and every other variable to one. -/
theorem jumpRate_dvd_jumpRate_iff (p k q l : ℕ) :
    jumpRate p k ∣ jumpRate q l ↔ p = q ∧ k = l := by
  refine ⟨fun h => ?_, ?_⟩
  · let ev := eval (R := ℤ) (Sum.elim (fun i => if i = p then 0 else 1)
      (fun i => if i = k then 0 else 1))
    have hd := map_dvd ev h
    simp [ev, jumpRate, xVar, uVar] at hd
    split at hd <;> split at hd <;> omega
  · rintro ⟨rfl, rfl⟩
    exact dvd_rfl

/-- The valuation of one rate on another is the indicator of equality of the two index pairs. -/
private theorem rate_order (p k q l : ℕ) :
    emultiplicity (jumpRate p k) (jumpRate q l) = if p = q ∧ k = l then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simpa using emultiplicity_pow_self_of_prime (jumpRate_prime p k) 1
  · exact emultiplicity_eq_zero.mpr ((jumpRate_dvd_jumpRate_iff ..).not.mpr h)

/-- The exponent defined by the cyclic sets is the polynomial multiplicity of the
corresponding jump rate in the canonical product. -/
theorem emultiplicity_jumpRate_eta {n : ℕ} (w : Equiv.Perm (Fin n)) {p k : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hpk : p + k ≤ n) :
    emultiplicity (jumpRate p k) (eta w) = etaExponent w p k := by
  classical
  simp only [eta, Finset.emultiplicity_prod (jumpRate_prime p k), particleRate, rate_order]
  have hrow (r : ℕ) (h : ℕ) (hh : h ∈ cSet w r) :
      (∑ q ∈ Icc 1 r, (if p = q ∧ k = n + 1 - h then (1 : ℕ∞) else 0)) =
        if h = n + 1 - k ∧ p ≤ r then 1 else 0 := by
    have hb := mem_cSet_bounds w hh
    by_cases he : h = n + 1 - k
    · have he' : k = n + 1 - h := by omega
      simp [eq_true he, eq_true he', show 1 ≤ p from hp]
    · have he' : k ≠ n + 1 - h := by omega
      simp [he, he']
  simp_rw [Finset.sum_congr rfl (hrow _)]
  have hcol (r : ℕ) :
      (∑ h ∈ cSet w r, (if h = n + 1 - k ∧ p ≤ r then (1 : ℕ∞) else 0)) =
        if p ≤ r ∧ n + 1 - k ∈ cSet w r then 1 else 0 := by
    by_cases h : p ≤ r <;> simp [h]
  simp_rw [hcol]
  rw [etaExponent, ite_eq_left ⟨hp, hk, hpk⟩, ← Finset.natCast_card_filter]
  congr 2
  ext r
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hr⟩, hpr, hh⟩
    exact ⟨⟨hpr, hr⟩, hh⟩
  · rintro ⟨⟨hpr, hr⟩, hh⟩
    exact ⟨⟨hp.trans_le hpr, hr⟩, hpr, hh⟩

end TasepSchubert
