/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Spectral
public import Mathlib.Algebra.MvPolynomial.PDeriv
import TasepSchubert.Attr
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The stationary equation from polynomial exchange

Cantini's passage from (23) to (25) is a coefficient calculation. The first site derivative
at the origin of a difference `f - sᵢ f` is the difference of two consecutive derivatives of
`f`. Consequently these terms telescope around the ring. In the cleared vector exchange
system the factor multiplying `f - sᵢ f` can be any polynomial whose constant term is one.
-/

public section

open MvPolynomial Finset

namespace TasepSchubert

/-- Differentiating a cleared bond equation at the origin extracts the flux at that bond. -/
theorem bond_flux_of_exchange {n : ℕ} {i j : Fin n} (hij : i ≠ j) {f q flux : SitePoly n}
    (hq : constantCoeff q = 1)
    (h : q * (f - rename (Equiv.swap i j) f) = (X i - X j) * flux) :
    constantCoeff (pderiv i f) - constantCoeff (pderiv j f) = constantCoeff flux := by
  have hs : pderiv i (rename (Equiv.swap i j) f) = rename (Equiv.swap i j) (pderiv j f) := by
    simpa only [Equiv.swap_apply_right] using pderiv_rename (Equiv.swap i j).injective j f
  have he := congrArg (fun z : SitePoly n => constantCoeff (pderiv i z)) h
  simpa only [pderiv_mul, map_sub, map_add, map_mul, hs, constantCoeff_rename,
    sub_self, mul_zero, zero_add, hq, one_mul, pderiv_X_self, pderiv_X_of_ne hij.symm,
    sub_zero, map_one, constantCoeff_X, zero_mul, add_zero] using he

/-- Cantini's vector exchange equation gives the stationary balance equation without assuming
stationarity, degree bounds or positivity. Here `q` clears the bond's rational denominator;
the proof uses only its constant coefficient. -/
@[tasep_schubert "lem_exchange_constant_balance"]
theorem isSteadyState_constant_of_vector_exchange {n : ℕ} (hn : 2 ≤ n)
    (G : Equiv.Perm (Fin n) → SitePoly n)
    (hbase : constantCoeff (G (Equiv.refl _)) = identityWeight n)
    (q : Equiv.Perm (Fin n) → Fin n → SitePoly n) (hq : ∀ w i, constantCoeff (q w i) = 1)
    (h : ∀ w i, q w i * (G w - rename (Equiv.swap i (nextSite i)) (G w)) =
      (X i - X (nextSite i)) *
        (C (incomingRate w i) * G (swapAdjacent w i) - C (outgoingRate w i) * G w)) :
    IsSteadyState (fun w => constantCoeff (G w)) := by
  refine ⟨hbase, fun w => ?_⟩
  have hj (i : Fin n) : i ≠ nextSite i := by
    intro hi
    have he := congrArg Fin.val hi
    change i.val = (i.val + 1) % n at he
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self] at he
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
  have e := congrArg (fun z : Fin n → WeightPoly => ∑ i, z i)
    (funext fun i => bond_flux_of_exchange (hj i) (hq w i) (h w i))
  have hr (i : Fin n) : nextSite i = finRotate n i := by
    cases n with
    | zero => exact i.elim0
    | succ m =>
      apply Fin.ext
      rw [coe_finRotate]
      change (i.val + 1) % (m + 1) = _
      split_ifs with hl
      · subst i
        simp
      · have hlt : i.val ≠ m := fun he => hl (Fin.ext he)
        rw [Nat.mod_eq_of_lt (by omega)]
  simp only [sum_sub_distrib, hr, map_sub, map_mul, constantCoeff_C] at e
  rw [Equiv.sum_comp (finRotate n) (fun i => constantCoeff (pderiv i (G w))), sub_self] at e
  simpa only [sum_mul] using (sub_eq_zero.mp e.symm).symm

end TasepSchubert
