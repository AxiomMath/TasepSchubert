/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.Rev
public import TasepSchubert.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import TasepSchubert.Proof.Exchange.StationaryUnique

/-!
# Reverse-complement symmetry of stationary weights

Reflecting sites reverses each bond, and complementing labels restores the clockwise
jump inequality. Exchanging the two parameter alphabets then preserves the jump rates
and the identity normalization. Polynomial uniqueness gives the claimed symmetry.
-/

@[expose] public section

namespace TasepSchubert.Symmetry

/-- Reverse the order of sites and complement every particle label. -/
def reverseComplement {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * w * Fin.revPerm

/-- The entry at `i` is the complement of the old entry at the reflected site. -/
@[simp] theorem reverseComplement_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    reverseComplement w i = (w i.rev).rev := rfl

/-- The increasing word is fixed by reverse-complement. -/
@[simp] theorem reverseComplement_refl (n : ℕ) :
    reverseComplement (Equiv.refl (Fin n)) = Equiv.refl (Fin n) := by
  ext i : 1
  exact Fin.rev_rev i

/-- Reversing and complementing twice restores the original word. -/
@[simp] theorem reverseComplement_reverseComplement {n : ℕ} (w : Equiv.Perm (Fin n)) :
    reverseComplement (reverseComplement w) = w := by
  ext i : 1
  simp

/-- Exchange the alphabets `x` and `u`, keeping the subscript of each variable. -/
noncomputable def swapAlphabets : WeightPoly ≃ₐ[ℤ] WeightPoly :=
  MvPolynomial.renameEquiv ℤ (Equiv.sumComm ℕ ℕ)

/-- A first-alphabet variable becomes a second-alphabet variable. -/
@[simp] theorem swapAlphabets_xVar (p : ℕ) : swapAlphabets (xVar p) = uVar p := by
  simp [swapAlphabets, xVar, uVar, MvPolynomial.renameEquiv_apply]

/-- A second-alphabet variable becomes a first-alphabet variable. -/
@[simp] theorem swapAlphabets_uVar (k : ℕ) : swapAlphabets (uVar k) = xVar k := by
  simp [swapAlphabets, xVar, uVar, MvPolynomial.renameEquiv_apply]

/-- Exchanging the alphabets transposes the two subscripts of a rate. -/
@[simp] theorem swapAlphabets_jumpRate (p k : ℕ) :
    swapAlphabets (jumpRate p k) = jumpRate k p := by
  simp [jumpRate, add_comm]

/-- The alphabet exchange is its own inverse. -/
@[simp] theorem swapAlphabets_swapAlphabets (f : WeightPoly) :
    swapAlphabets (swapAlphabets f) = f := by
  have h : swapAlphabets.toAlgHom.comp swapAlphabets.toAlgHom = AlgHom.id ℤ WeightPoly := by
    apply MvPolynomial.algHom_ext
    rintro (p | k)
    · change swapAlphabets (swapAlphabets (xVar p)) = xVar p
      rw [swapAlphabets_xVar, swapAlphabets_uVar]
    · change swapAlphabets (swapAlphabets (uVar k)) = uVar k
      rw [swapAlphabets_uVar, swapAlphabets_xVar]
  exact congrArg (fun g : WeightPoly →ₐ[ℤ] WeightPoly => g f) h

/-- The complementary ordered labels have the original rate in the exchanged alphabets. -/
private theorem swapAlphabets_particleRate (n p h : ℕ) (hp : 0 < p) (hpn : p ≤ n) :
    swapAlphabets (particleRate n p h) = particleRate n (n + 1 - h) (n + 1 - p) := by
  rw [particleRate, swapAlphabets_jumpRate, particleRate]
  congr 1
  omega

/-- Alphabet exchange preserves the identity normalization by reflecting the two labels in
its product. In particular, the exponent `h - p - 1` is unchanged. -/
@[simp] theorem swapAlphabets_identityWeight (n : ℕ) :
    swapAlphabets (identityWeight n) = identityWeight n := by
  let reflect : (Σ _ : ℕ, ℕ) → Σ _ : ℕ, ℕ := fun a => ⟨n + 1 - a.2, n + 1 - a.1⟩
  simp only [identityWeight, map_prod, map_pow, Finset.prod_sigma']
  refine Finset.prod_nbij' reflect reflect ?mem ?mem ?inv ?inv ?_
  · rintro ⟨h, p⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, reflect] at hp ⊢
    omega
  · rintro ⟨h, p⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [reflect, show n + 1 - (n + 1 - h) = h by omega,
      show n + 1 - (n + 1 - p) = p by omega]
  · rintro ⟨h, p⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [reflect, swapAlphabets_particleRate n p h (by omega) (by omega)]
    congr 1
    omega

/-- The bond starting at the reflection of the old end terminates at the reflected start. -/
private theorem nextSite_rev_nextSite {n : ℕ} (i : Fin n) :
    nextSite (nextSite i).rev = i.rev := by
  apply Fin.ext
  change ((nextSite i).rev.val + 1) % n = i.rev.val
  by_cases h : i.val + 1 = n
  · have hval : (nextSite i).val = 0 := by simp [nextSite, h]
    have hwrap : (nextSite i).rev.val + 1 = n := by
      simp only [Fin.val_rev, hval]
      omega
    rw [hwrap, Nat.mod_self]
    simp only [Fin.val_rev]
    omega
  · have hval : (nextSite i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hlt : (nextSite i).rev.val + 1 < n := by
      simp only [Fin.val_rev, hval]
      omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [Fin.val_rev, hval]
    omega

/-- Reflection on clockwise bonds, indexed by their starting sites. -/
private def reverseBond (n : ℕ) : Equiv.Perm (Fin n) :=
  (show Function.Involutive (fun i : Fin n => (nextSite i).rev) from fun i => by
    change (nextSite (nextSite i).rev).rev = i
    rw [nextSite_rev_nextSite, Fin.rev_rev]).toPerm _

/-- On bond indices the new start is the reflection of the old end. -/
private theorem reverseBond_apply {n : ℕ} (i : Fin n) :
    reverseBond n i = (nextSite i).rev := rfl

/-- The new end is the reflection of the old start. -/
private theorem nextSite_reverseBond {n : ℕ} (i : Fin n) :
    nextSite (reverseBond n i) = i.rev := nextSite_rev_nextSite i

/-- Swapping a bond and then taking reverse-complement swaps the reflected bond. -/
private theorem reverseComplement_swapAdjacent {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    reverseComplement (swapAdjacent w i) =
      swapAdjacent (reverseComplement w) (reverseBond n i) := by
  let r : Equiv.Perm (Fin n) := Fin.revPerm
  change r * (w * Equiv.swap i (nextSite i)) * r =
    (r * w * r) * Equiv.swap (reverseBond n i) (nextSite (reverseBond n i))
  have hswap : r * Equiv.swap (reverseBond n i) (nextSite (reverseBond n i)) =
      Equiv.swap i (nextSite i) * r := by
    rw [Equiv.mul_swap_eq_swap_mul, nextSite_reverseBond, reverseBond_apply]
    simp only [r, Fin.revPerm_apply, Fin.rev_rev]
    rw [Equiv.swap_comm]
  simp only [mul_assoc, hswap]

/-- Reflection preserves the allowed-jump test and transposes the direction rate. -/
private theorem swapAlphabets_outgoingRate {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    swapAlphabets (outgoingRate (reverseComplement w) (reverseBond n i)) = outgoingRate w i := by
  rw [outgoingRate, outgoingRate, nextSite_reverseBond, reverseBond_apply]
  have hlt : (w (nextSite i)).rev < (w i).rev ↔ w i < w (nextSite i) := by
    rw [Fin.rev_lt_iff, Fin.rev_rev]
  simp only [reverseComplement_apply, Fin.rev_rev, hlt]
  split_ifs
  · simp only [particleRate, swapAlphabets_jumpRate, Fin.val_rev]
    congr 1 <;> omega
  · exact map_zero swapAlphabets

/-- The incoming rate transforms in the same way, by applying the outgoing result after
swapping the bond. -/
private theorem swapAlphabets_incomingRate {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    swapAlphabets (incomingRate (reverseComplement w) (reverseBond n i)) = incomingRate w i := by
  rw [incomingRate, ← reverseComplement_swapAdjacent, swapAlphabets_outgoingRate, incomingRate]

/-- Reverse-complement and alphabet exchange carry a normalized stationary family to another
normalized stationary family. Both balance sums are reindexed by reflected clockwise bonds. -/
theorem isSteadyState_reverseComplement {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) :
    IsSteadyState (fun w => swapAlphabets (ψ (reverseComplement w))) := by
  refine ⟨?_, fun w => ?_⟩
  · simp only [reverseComplement_refl, hψ.1, swapAlphabets_identityWeight]
  · have h := congrArg swapAlphabets (hψ.2 (reverseComplement w))
    simp only [map_mul, map_sum] at h
    rw [← Equiv.sum_comp (reverseBond n) (fun i =>
          swapAlphabets (outgoingRate (reverseComplement w) i)),
        ← Equiv.sum_comp (reverseBond n) (fun i =>
          swapAlphabets (incomingRate (reverseComplement w) i) *
            swapAlphabets (ψ (swapAdjacent (reverseComplement w) i)))] at h
    simpa only [swapAlphabets_outgoingRate, swapAlphabets_incomingRate,
      ← reverseComplement_swapAdjacent] using h

/-- The reverse-complemented word has the original normalized weight after exchanging `x`
and `u`, as in the proof of Lemma 4.4. -/
theorem steady_reverseComplement {n : ℕ} (_hn : 3 ≤ n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) :
    swapAlphabets (ψ (reverseComplement w)) = ψ w :=
  congrFun ((isSteadyState_reverseComplement hψ).unique hψ) w

end TasepSchubert.Symmetry
