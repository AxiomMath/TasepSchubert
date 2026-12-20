/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Schubert
public import TasepSchubert.Definitions
public import TasepSchubert.Proof.Symmetry.Reverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Sigma
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import TasepSchubert.Proof.Encoding

/-!
# Reassembling the canonical rate product

Each occurrence in the defining product of `eta` determines a jump-rate pair. Its fiber
consists of the cyclic intervals counted by `etaExponent`. Transposing the exponent function
therefore exchanges the two parameter alphabets in the product.
-/

public section

namespace TasepSchubert.Symmetry

open Finset

/-- The triples `(r,h,p)` indexing the factors of the defining product. -/
private abbrev EtaOccurrence := Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- There is one occurrence for every interval, cyclic label, and lower label in `eta`. -/
private def etaOccurrences {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset EtaOccurrence :=
  (Icc 1 (n - 2)).sigma fun r => (cSet w r).sigma fun _ => Icc 1 r

/-- The two subscripts of the jump rate contributed by a factor occurrence. -/
private def etaPair (n : ℕ) (a : EtaOccurrence) : ℕ × ℕ :=
  (a.2.2, n + 1 - a.2.1)

/-- Every factor in the defining product is an allowed rate. -/
private theorem etaPair_mem {n : ℕ} (w : Equiv.Perm (Fin n)) {a : EtaOccurrence}
    (ha : a ∈ etaOccurrences w) : etaPair n a ∈ schubertRatePairs n := by
  rcases a with ⟨r, h, p⟩
  simp only [etaOccurrences, mem_sigma, mem_Icc] at ha
  obtain ⟨⟨_, _⟩, hh, hp, hpr⟩ := ha
  obtain ⟨hrh, hhn⟩ := mem_cSet_bounds w hh
  change (p, n + 1 - h) ∈ schubertRatePairs n
  exact mem_schubertRatePairs.mpr ⟨by omega, by omega, by omega⟩

/-- For fixed subscripts, forgetting the two labels sends the factor occurrences bijectively
onto the intervals in the definition of that exponent. -/
private theorem card_etaPair_fiber {n : ℕ} (w : Equiv.Perm (Fin n)) {p k : ℕ}
    (ha : (p, k) ∈ schubertRatePairs n) :
    ((etaOccurrences w).filter (fun a => etaPair n a = (p, k))).card = etaExponent w p k := by
  obtain ⟨hp, hk, hpk⟩ := mem_schubertRatePairs.mp ha
  rw [etaExponent, ite_eq_left ⟨hp, hk, hpk⟩]
  refine Finset.card_bij' (fun a _ => a.1) (fun r _ => ⟨r, n + 1 - k, p⟩) ?_ ?_ ?_ ?_
  · rintro ⟨r, h, q⟩ hq
    simp only [mem_filter, etaOccurrences, mem_sigma, mem_Icc, etaPair, Prod.mk.injEq] at hq ⊢
    obtain ⟨⟨⟨_, hr⟩, hh, _, hqr⟩, rfl, he⟩ := hq
    have hh' := mem_cSet_bounds w hh
    rw [show n + 1 - k = h by omega]
    exact ⟨⟨hqr, hr⟩, hh⟩
  · intro r hr
    simp only [mem_filter, etaOccurrences, mem_sigma, mem_Icc, etaPair, Prod.mk.injEq] at hr ⊢
    obtain ⟨⟨hpr, hr⟩, hh⟩ := hr
    exact ⟨⟨⟨by omega, hr⟩, hh, hp, hpr⟩, trivial, by omega⟩
  · rintro ⟨r, h, q⟩ hq
    simp only [mem_filter, etaOccurrences, mem_sigma, etaPair, Prod.mk.injEq] at hq
    obtain ⟨⟨_, hh, _⟩, rfl, he⟩ := hq
    have hh' := mem_cSet_bounds w hh
    change (⟨r, n + 1 - k, q⟩ : EtaOccurrence) = ⟨r, h, q⟩
    rw [show n + 1 - k = h by omega]
  · intro r _
    rfl

/-- Grouping the defining factors of `eta` by their rate pairs gives exactly the powers
specified by `etaExponent`. -/
theorem eta_eq_prod_jumpRate_pow {n : ℕ} (w : Equiv.Perm (Fin n)) :
    eta w = ∏ a ∈ schubertRatePairs n, jumpRate a.1 a.2 ^ etaExponent w a.1 a.2 := by
  simp only [eta, particleRate, Finset.prod_sigma']
  change (∏ a ∈ etaOccurrences w, jumpRate (etaPair n a).1 (etaPair n a).2) = _
  rw [← Finset.prod_fiberwise_of_maps_to' (fun a ha => etaPair_mem w ha)
    (fun a => jumpRate a.1 a.2)]
  apply Finset.prod_congr rfl
  rintro ⟨p, k⟩ ha
  rw [Finset.prod_const, card_etaPair_fiber w ha]

/-- If reverse-complement transposes the rate multiplicities, exchanging the alphabets in
its canonical rate product recovers `eta w`. -/
theorem swapAlphabets_eta_of_exponent_transpose {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : ∀ p k, 0 < p → 0 < k → p + k ≤ n →
      etaExponent (reverseComplement w) p k = etaExponent w k p) :
    swapAlphabets (eta (reverseComplement w)) = eta w := by
  rw [eta_eq_prod_jumpRate_pow (reverseComplement w), eta_eq_prod_jumpRate_pow w]
  simp only [map_prod, map_pow, swapAlphabets_jumpRate]
  refine Finset.prod_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · rintro ⟨p, k⟩
    change (p, k) ∈ schubertRatePairs n ↔ (k, p) ∈ schubertRatePairs n
    simp only [mem_schubertRatePairs]
    omega
  · rintro ⟨p, k⟩ ha
    obtain ⟨hp, hk, hpk⟩ := mem_schubertRatePairs.mp ha
    change jumpRate k p ^ etaExponent (reverseComplement w) p k =
      jumpRate k p ^ etaExponent w k p
    rw [h p k hp hk hpk]

end TasepSchubert.Symmetry
