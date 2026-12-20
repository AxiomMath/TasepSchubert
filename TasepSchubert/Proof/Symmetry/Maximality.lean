/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Proof.Symmetry.Reverse
import TasepSchubert.Attr
import TasepSchubert.Defs.Schubert
import TasepSchubert.Proof.Eta
import TasepSchubert.Proof.Exchange.AllRanks
import TasepSchubert.Proof.MaximalityAll
import TasepSchubert.Proof.Symmetry.EtaProduct
import TasepSchubert.Proof.Symmetry.RateMultiplicity
import Mathlib.RingTheory.Multiplicity

/-!
# Lemma 4.4 by symmetry and maximality

Maximality identifies each exponent with the multiplicity of that jump rate in the stationary
weight. Reflecting sites, complementing particles and interchanging the alphabets therefore
transposes the matrix of exponents. Only its monotonicity in the first index has to be read
from the defining product.
-/

public section

namespace TasepSchubert

open Symmetry

/-- No factor in the quotient left by maximality contributes to the order of a jump rate. -/
theorem emultiplicity_jumpRate_steady (hkw : KimWilliamsMonomial) {n : ℕ} (hn : 3 ≤ n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hpk : p + k ≤ n) :
    emultiplicity (jumpRate p k) (ψ w) = etaExponent w p k := by
  obtain ⟨F, hF, hmax⟩ := maximality_all_words cantiniExchange hkw hn ψ hψ w
  rw [hF, emultiplicity_mul (jumpRate_prime p k),
    emultiplicity_eq_zero.mpr (hmax (p, k) (mem_schubertRatePairs.mpr ⟨hp, hk, hpk⟩)),
    add_zero, emultiplicity_jumpRate_eta w hp hk hpk]

/-- The maximal jump-rate factor has transposed multiplicities at the reverse-complement
word. Outside the staircase both exponents are zero. -/
theorem etaExponent_reverseComplement (hkw : KimWilliamsMonomial) {n : ℕ} (hn : 3 ≤ n)
    (w : Equiv.Perm (Fin n)) (p k : ℕ) :
    etaExponent (reverseComplement w) k p = etaExponent w p k := by
  by_cases h : 0 < p ∧ 0 < k ∧ p + k ≤ n
  · obtain ⟨hp, hk, hpk⟩ := h
    obtain ⟨ψ, hψ, _⟩ := cantiniStationarity n hn
    have he := emultiplicity_map_eq swapAlphabets (a := jumpRate k p)
      (b := ψ (reverseComplement w))
    rw [swapAlphabets_jumpRate, steady_reverseComplement hn hψ,
      emultiplicity_jumpRate_steady hkw hn hψ w hp hk hpk,
      emultiplicity_jumpRate_steady hkw hn hψ _ hk hp (by omega)] at he
    exact_mod_cast he.symm
  · have h' : ¬(0 < k ∧ 0 < p ∧ k + p ≤ n) := by omega
    simp [etaExponent, h, h']

/-- Alphabet exchange carries the entire maximal rate product at the reflected word to the
maximal rate product of the original word. -/
theorem swapAlphabets_eta_reverseComplement (hkw : KimWilliamsMonomial) {n : ℕ} (hn : 3 ≤ n)
    (w : Equiv.Perm (Fin n)) : swapAlphabets (eta (reverseComplement w)) = eta w :=
  swapAlphabets_eta_of_exponent_transpose w fun p k _ _ _ =>
    etaExponent_reverseComplement hkw hn w k p

/-- Lemma 4.4 by the paper's argument: transfer the obvious monotonicity in the first
index to the second index at the reflected word, using symmetry of the maximal factor. -/
@[tasep_schubert "lem_eta_by_symmetry"]
theorem lem_eta_of_maximality (hkw : KimWilliamsMonomial) : ∀ {n : ℕ} (_hn : 3 ≤ n)
    (w : Equiv.Perm (Fin n)),
    (∀ p p' k, 1 ≤ p → p ≤ p' → p' < n → 1 ≤ k → k < n →
      etaExponent w p' k ≤ etaExponent w p k) ∧
    (∀ p k k', 1 ≤ p → p < n → 1 ≤ k → k ≤ k' → k' < n →
      etaExponent w p k' ≤ etaExponent w p k) := by
  intro n hn w
  constructor
  · intro p q k hp hpq _ _ _
    exact etaExponent_antitone_first w k hp (hp.trans hpq) hpq
  · intro p k l _ _ hk hkl _
    rw [← etaExponent_reverseComplement hkw hn w p l,
      ← etaExponent_reverseComplement hkw hn w p k]
    exact etaExponent_antitone_first (reverseComplement w) p hk (hk.trans hkl) hkl

end TasepSchubert
