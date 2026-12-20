/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Rotate
import TasepSchubert.Proof.Exchange.StationaryUnique
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Cyclic symmetry from polynomial uniqueness

The balance operator on rotation-invariant families is singular: the sum of its entries
always vanishes. Clearing denominators gives a nonzero invariant polynomial solution.
Polynomial uniqueness at fixed normalization then forces every stationary family to be invariant.
-/

public section

open scoped nonZeroDivisors

namespace TasepSchubert.LogConcavity

/-- The clockwise successor is the cyclic permutation of sites. -/
private theorem nextSite_rotate {n : ℕ} (i : Fin n) : nextSite i = finRotate n i := by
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
      rw [Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]

/-- Advancing the bond index and shifting the word reindex the same swap. -/
private theorem swap_shift {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    swapAdjacent (w * finRotate n) i = swapAdjacent w (finRotate n i) * finRotate n := by
  change w * finRotate n * Equiv.swap i (nextSite i) =
    w * Equiv.swap (finRotate n i) (nextSite (finRotate n i)) * finRotate n
  rw [mul_assoc, Equiv.mul_swap_eq_swap_mul, ← mul_assoc, nextSite_rotate i,
    nextSite_rotate (finRotate n i)]

/-- Swapping the same bond twice is trivial. -/
private theorem swap_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun w : Equiv.Perm (Fin n) => swapAdjacent w i) := by
  intro w
  simp only [swapAdjacent, ← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]

/-- The net flux is the outgoing sum minus the incoming sum. -/
private noncomputable def netFlux {n : ℕ} {R : Type*} [CommRing R] (g : WeightPoly →+* R)
    (f : Equiv.Perm (Fin n) → R) (w : Equiv.Perm (Fin n)) : R :=
  (∑ i, g (outgoingRate w i)) * f w - ∑ i, g (incomingRate w i) * f (swapAdjacent w i)

/-- The flux of a cyclically invariant family is cyclically invariant. -/
private theorem netFlux_shift {n : ℕ} {R : Type*} [CommRing R] (g : WeightPoly →+* R)
    (f : Equiv.Perm (Fin n) → R) (hf : ∀ w, f (w * finRotate n) = f w)
    (w : Equiv.Perm (Fin n)) : netFlux g f (w * finRotate n) = netFlux g f w := by
  have ho (v : Equiv.Perm (Fin n)) (i : Fin n) :
      outgoingRate (v * finRotate n) i = outgoingRate v (finRotate n i) := by
    simp only [outgoingRate, Equiv.Perm.mul_apply, nextSite_rotate]
  have hi (i : Fin n) : incomingRate (w * finRotate n) i =
      incomingRate w (finRotate n i) := by
    rw [incomingRate, swap_shift, ho, incomingRate]
  simp only [netFlux, ho, hi, swap_shift, hf]
  rw [Equiv.sum_comp (finRotate n) (fun i => g (outgoingRate w i)),
    Equiv.sum_comp (finRotate n) (fun i => g (incomingRate w i) * f (swapAdjacent w i))]

/-- Flux cancels pairwise between the two ends of each bond transition. -/
private theorem sum_netFlux {n : ℕ} {R : Type*} [CommRing R] (g : WeightPoly →+* R)
    (f : Equiv.Perm (Fin n) → R) : ∑ w, netFlux g f w = 0 := by
  classical
  simp only [netFlux, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp ((swap_involutive i).toPerm (fun w => swapAdjacent w i))
    (fun w => g (outgoingRate w i) * f w)).symm

/-- Rotation-invariant vectors form a finite-dimensional subspace of the state vectors. -/
private def invariantVectors (n : ℕ) (K : Type*) [Field K] :
    Submodule K (Equiv.Perm (Fin n) → K) where
  carrier := {f | ∀ w, f (w * finRotate n) = f w}
  add_mem' hf hh w := congrArg₂ (· + ·) (hf w) (hh w)
  zero_mem' _ := rfl
  smul_mem' a _ hf w := congrArg (a * ·) (hf w)

/-- The flux operator on rotation-invariant vectors. -/
private noncomputable def invariantFlux {n : ℕ} {K : Type*} [Field K] (g : WeightPoly →+* K) :
    invariantVectors n K →ₗ[K] invariantVectors n K where
  toFun f := ⟨netFlux g f.val, netFlux_shift g f.val f.property⟩
  map_add' f h := by
    apply Subtype.ext
    funext w
    simp only [netFlux, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' a f := by
    apply Subtype.ext
    funext w
    simp only [RingHom.id_apply, netFlux, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.mul_sum, mul_left_comm a]

/-- Conservation makes the invariant flux endomorphism singular, since the constant one
vector is invariant and has nonzero total sum in characteristic zero. -/
private theorem exists_invariant_flux_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (g : WeightPoly →+* K) :
    ∃ f : Equiv.Perm (Fin n) → K, f ≠ 0 ∧ (∀ w, f (w * finRotate n) = f w) ∧
      ∀ w, netFlux g f w = 0 := by
  let F := invariantFlux (n := n) g
  have hnot : ¬ Function.Surjective F := by
    intro hs
    let one : invariantVectors n K := ⟨fun _ => 1, fun _ => rfl⟩
    obtain ⟨f, hf⟩ := hs one
    have h := congrArg (fun p : invariantVectors n K => ∑ w, p.val w) hf
    change (∑ w, netFlux g f.val w) = ∑ _ : Equiv.Perm (Fin n), (1 : K) at h
    rw [sum_netFlux] at h
    let : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl _⟩
    have hc : Fintype.card (Equiv.Perm (Fin n)) ≠ 0 := Fintype.card_ne_zero
    have hp : (Fintype.card (Equiv.Perm (Fin n)) : K) ≠ 0 := Nat.cast_ne_zero.mpr hc
    exact hp (by simpa using h.symm)
  have hker : ¬ ∀ f, F f = 0 → f = 0 := fun hk =>
    hnot (LinearMap.surjective_of_injective
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hk)))
  push Not at hker
  obtain ⟨f, hf, hne⟩ := hker
  exact ⟨f.val, fun h => hne (Subtype.ext h), f.property,
    fun w => congrArg (fun p : invariantVectors n K => p.val w) hf⟩

/-- Clearing a common denominator gives an invariant polynomial family in the flux kernel. -/
private theorem exists_invariant_polynomial_flux_zero (n : ℕ) :
    ∃ f : Equiv.Perm (Fin n) → WeightPoly, f ≠ 0 ∧ (∀ w, f (w * finRotate n) = f w) ∧
      ∀ w, netFlux (RingHom.id WeightPoly) f w = 0 := by
  let K := FractionRing WeightPoly
  let g : WeightPoly →+* K := algebraMap WeightPoly K
  have hg : Function.Injective g := IsFractionRing.injective WeightPoly K
  let : CharZero K := charZero_of_injective_algebraMap hg
  obtain ⟨f, hne, hrot, hflux⟩ := exists_invariant_flux_zero (n := n) g
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite WeightPoly⁰ f
  choose φ hφ using hb
  have hφ' (w : Equiv.Perm (Fin n)) : g (φ w) = g b.val * f w := by
    simpa only [g, Algebra.smul_def] using hφ w
  have hb' : g b.val ≠ 0 := fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    (hg (h.trans (map_zero _).symm))
  refine ⟨φ, ?_, fun w => hg (by rw [hφ', hφ', hrot]), ?_⟩
  · intro hz
    apply hne
    funext w
    have he := hφ' w
    rw [hz, Pi.zero_apply, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hb'
  · intro w
    apply hg
    simp only [netFlux, RingHom.id_apply, map_sub, map_mul, map_sum, hφ',
      mul_left_comm _ (g b.val), ← Finset.mul_sum, ← mul_sub, map_zero]
    change g b.val * netFlux g f w = 0
    rw [hflux w, mul_zero]

/-- Every polynomial flux-kernel vector is proportional to a given normalized steady family. -/
private theorem proportional_of_flux_zero {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) {f : Equiv.Perm (Fin n) → WeightPoly}
    (hf : ∀ w, netFlux (RingHom.id WeightPoly) f w = 0) (w : Equiv.Perm (Fin n)) :
    ψ (Equiv.refl _) * f w = f (Equiv.refl _) * ψ w := by
  let d (v : Equiv.Perm (Fin n)) := ψ (Equiv.refl _) * f v - f (Equiv.refl _) * ψ v
  have hf' (v : Equiv.Perm (Fin n)) : (∑ i, outgoingRate v i) * f v =
      ∑ i, incomingRate v i * f (swapAdjacent v i) := sub_eq_zero.mp (hf v)
  have hd : IsSteadyState (fun v => ψ v + d v) := by
    refine ⟨?_, fun v => ?_⟩
    · simp [d, mul_comm, hψ.1]
    · simp only [d, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_left_comm _ (ψ (Equiv.refl _)), mul_left_comm _ (f (Equiv.refl _)),
        ← Finset.mul_sum, hf' v, hψ.2 v]
  have he := congrFun (hψ.unique hd) w
  exact sub_eq_zero.mp (add_left_cancel (he.symm.trans (add_zero _).symm))

/-- Polynomial steady states are rotation invariant, without the spectral exchange input. -/
theorem steady_shift {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) (hzero : ψ (Equiv.refl _) ≠ 0)
    (w : Equiv.Perm (Fin n)) (k : ℕ) : ψ ((finRotate n ^ k).trans w) = ψ w := by
  obtain ⟨f, hne, hr, hf⟩ := exists_invariant_polynomial_flux_zero n
  have hprop := proportional_of_flux_zero hψ hf
  have hf₀ : f (Equiv.refl _) ≠ 0 := by
    intro hz
    apply hne
    funext v
    exact (mul_eq_zero.mp ((hprop v).trans (by rw [hz, zero_mul]))).resolve_left hzero
  change ψ (w * finRotate n ^ k) = ψ w
  induction k with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    apply mul_left_cancel₀ hf₀
    rw [← hprop, ← hprop, hr]

end TasepSchubert.LogConcavity
