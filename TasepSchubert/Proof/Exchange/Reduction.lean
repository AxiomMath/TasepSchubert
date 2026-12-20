/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Integral
import TasepSchubert.Attr
import TasepSchubert.Proof.Exchange.Balance
import TasepSchubert.Proof.Exchange.StationaryUnique
import TasepSchubert.Proof.StationaryProperties
import Mathlib.Tactic.Ring

/-!
# Reduction of spectral existence to rational scattering

A normalized rational solution of the cyclic vector exchange system automatically extends
any given normalized steady family. Its coefficients need not be assumed integral, bounded
in degree, or known to specialize to stationary weights. Existence of the rational solution
itself is a separate question: it is not a consequence of this reduction.
-/

@[expose] public section

open MvPolynomial

namespace TasepSchubert.Exchange

/-- The denominator of the jump probability at one bond in Cantini's local scattering matrix,
written in the reciprocal site variables. It is the same at the two states of a swap. -/
noncomputable def bondDenominator {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : SitePoly n :=
  let j := nextSite i
  let p := min (w i) (w j)
  let h := max (w i) (w j)
  (1 - C (vVar n (h.val + 1)) * X i) * (1 + C (xVar (p.val + 1)) * X j)

/-- Integral descent and balance construct the stationary family as well as its spectral
extension. No prior choice of stationary family is needed for this construction. -/
theorem exists_steady_and_spectral_of_rational_exchange {n : ℕ} (hn : 3 ≤ n)
    {A : Type*} [CommRing A] [IsDomain A] (ι : SitePoly n →+* A) (hι : Function.Injective ι)
    (S : Equiv.Perm (Fin n) → A →+* A) (hS : ∀ s f, S s (ι f) = ι (rename s f))
    (F : Equiv.Perm (Fin n) → A)
    (hbase : F (Equiv.refl _) = ι (C (identityWeight n) * initialSiteFactors n))
    (hrot : ∀ w, F ((finRotate n).symm.trans w) = S (finRotate n) (F w))
    (h : ∀ w i, ι (bondDenominator w i) * (F w - S (Equiv.swap i (nextSite i)) (F w)) =
      ι (X i - X (nextSite i)) *
        (ι (C (incomingRate w i)) * F (swapAdjacent w i) - ι (C (outgoingRate w i)) * F w)) :
    ∃ ψ G, IsSteadyState ψ ∧ IsSpectralFamily ψ G ∧ (∀ w, F w = ι (G w)) ∧
      ∀ w, C (eta w) ∣ G w := by
  have hex : ClearedExchange ι S F := by
    intro w i j hij hdesc
    have e : nextSite i = j := Fin.ext (by
      change (i.val + 1) % n = j.val
      rw [← hij, Nat.mod_eq_of_lt j.isLt])
    have he := h w i
    simp only [incomingRate, outgoingRate, swapAdjacent, bondDenominator, e, Equiv.trans_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, hdesc, not_lt.mpr hdesc.le, ite_false,
      ite_true, min_eq_right hdesc.le, max_eq_left hdesc.le, map_zero, zero_mul, sub_zero] at he
    dsimp only
    rw [he, map_mul]
    simp only [particleRate, jumpRate, vVar, mul_assoc, mul_left_comm]
  obtain ⟨G, hG, hdiv, hspec⟩ := spectral_of_exchange hn ι hι S hS F
    (by simpa only [eta_refl] using hbase) hrot hex
  have hid : G (Equiv.refl _) = C (identityWeight n) * initialSiteFactors n :=
    hι ((hG _).symm.trans hbase)
  have hstat := isSteadyState_constant_of_vector_exchange (n := n) (by omega) G
    (by rw [hid]; simp [initialSiteFactors]) bondDenominator
    (by intro w i; simp [bondDenominator]) (by
      intro w i
      apply hι
      simpa only [map_mul, map_sub, ← hS, ← hG] using h w i)
  exact ⟨_, G, hstat, hspec, hG, hdiv⟩

/-- A normalized solution of Cantini's cyclic vector system over a domain containing the site
polynomials yields an integral solution and has the prescribed stationary specialization. The
embedding can in particular be the full rational function field embedding. -/
@[tasep_schubert "lem_exchange_normalized_descent"]
theorem exists_spectralFamily_of_rational_exchange {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    {A : Type*} [CommRing A] [IsDomain A] (ι : SitePoly n →+* A) (hι : Function.Injective ι)
    (S : Equiv.Perm (Fin n) → A →+* A) (hS : ∀ s f, S s (ι f) = ι (rename s f))
    (F : Equiv.Perm (Fin n) → A)
    (hbase : F (Equiv.refl _) = ι (C (identityWeight n) * initialSiteFactors n))
    (hrot : ∀ w, F ((finRotate n).symm.trans w) = S (finRotate n) (F w))
    (h : ∀ w i, ι (bondDenominator w i) * (F w - S (Equiv.swap i (nextSite i)) (F w)) =
      ι (X i - X (nextSite i)) *
        (ι (C (incomingRate w i)) * F (swapAdjacent w i) - ι (C (outgoingRate w i)) * F w)) :
    ∃ G, IsSpectralFamily ψ G ∧ (∀ w, F w = ι (G w)) ∧ ∀ w, C (eta w) ∣ G w := by
  obtain ⟨φ, G, hφ, hG⟩ := exists_steady_and_spectral_of_rational_exchange hn ι hι S hS F
    hbase hrot h
  exact ⟨G, hφ.unique hψ ▸ hG⟩

end TasepSchubert.Exchange
