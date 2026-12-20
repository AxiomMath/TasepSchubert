/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Local
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.Ring

/-!
# Local updates on permutation states

The scalar inversion and Yang–Baxter identities lift from two and three labels, respectively,
to permutations: all sites outside those involved in the identity are held fixed.
-/

@[expose] public section

namespace TasepSchubert.Exchange

variable {I K : Type*} [DecidableEq I]

/-- Swap two sites of a permutation. -/
def swapWord (i j : I) (w : Equiv.Perm I) : Equiv.Perm I := (Equiv.swap i j).trans w

/-- The left site receives the right label. -/
@[simp] theorem swapWord_left (i j : I) (w : Equiv.Perm I) : swapWord i j w i = w j := by
  simp [swapWord]

/-- The right site receives the left label. -/
@[simp] theorem swapWord_right (i j : I) (w : Equiv.Perm I) : swapWord i j w j = w i := by
  simp [swapWord]

/-- Swapping the same two sites twice restores the original word. -/
@[simp] theorem swapWord_swapWord (i j : I) (w : Equiv.Perm I) :
    swapWord i j (swapWord i j w) = w := by
  ext k : 1
  change w (Equiv.swap i j (Equiv.swap i j k)) = w k
  rw [Equiv.swap_apply_self]

/-- A word changes only at the swapped sites. -/
theorem swapWord_of_ne (i j : I) (w : Equiv.Perm I) (k : I) (hi : k ≠ i) (hj : k ≠ j) :
    swapWord i j w k = w k := by
  simp only [swapWord, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi hj]

variable [LinearOrder I] [Field K]

/-- The update at a pair of sites on the space of functions of a permutation. -/
def bondUpdate (x v : I → K) (a b : K) (i j : I) (f : Equiv.Perm I → K)
    (w : Equiv.Perm I) : K :=
  if w i < w j then keepWeight (x (w i)) (v (w j)) a b * f w
  else if w j < w i then f w + (1 - keepWeight (x (w j)) (v (w i)) a b) * f (swapWord i j w)
  else f w

/-- Reversing a bond's spectral parameters inverts its update. -/
theorem bondUpdate_inverse (x v : I → K) (a b : K) (i j : I) (f : Equiv.Perm I → K)
    (hx : ∀ l, 1 + x l * a ≠ 0 ∧ 1 + x l * b ≠ 0)
    (hv : ∀ l, 1 - v l * a ≠ 0 ∧ 1 - v l * b ≠ 0) :
    bondUpdate x v a b i j (bondUpdate x v b a i j f) = f := by
  funext w
  let g : I → I → K := fun l _ => if l = w i then f w else f (swapWord i j w)
  by_cases he : w i = w j
  · simp [bondUpdate, he]
  · simpa only [g, updatePair, bondUpdate, swapWord_left, swapWord_right, swapWord_swapWord,
      eq_self, ite_true, ite_eq_right (Ne.symm he)] using
      updatePair_inverse x v a b g (w i) (w j) hx hv

/-- Updates at disjoint pairs of sites commute. -/
theorem bondUpdate_far (x v : I → K) (a b c d : K) (i j k l : I)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Equiv.Perm I → K) :
    bondUpdate x v a b i j (bondUpdate x v c d k l f) =
      bondUpdate x v c d k l (bondUpdate x v a b i j f) := by
  have hcomm (w : Equiv.Perm I) : swapWord k l (swapWord i j w) =
      swapWord i j (swapWord k l w) := by
    have he := Equiv.mul_swap_eq_swap_mul (Equiv.swap i j) k l
    rw [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
      Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm] at he
    exact congrArg (fun e : Equiv.Perm I => e.trans w) he
  funext w
  simp only [bondUpdate, swapWord_of_ne _ _ _ _ hik.symm hjk.symm,
    swapWord_of_ne _ _ _ _ hil.symm hjl.symm, swapWord_of_ne _ _ _ _ hik hil,
    swapWord_of_ne _ _ _ _ hjk hjl, hcomm]
  split_ifs <;> ring

/-- Two weights agree on the orbit fixing the sites outside a given triple if their
restrictions are given by the same function of the three varying labels. -/
private def OnTriple (i j k : I) (w : Equiv.Perm I) (f : Equiv.Perm I → K)
    (g : I → I → I → K) : Prop :=
  ∀ u : Equiv.Perm I, (∀ l, l ≠ i → l ≠ j → l ≠ k → u l = w l) →
    f u = g (u i) (u j) (u k)

omit [DecidableEq I] in
/-- Holding all other sites fixed identifies a permutation by its three varying labels. -/
private theorem exists_onTriple (i j k : I) (w : Equiv.Perm I) (f : Equiv.Perm I → K) :
    ∃ g, OnTriple i j k w f g := by
  classical
  let P (a b c : I) (u : Equiv.Perm I) :=
    (∀ l, l ≠ i → l ≠ j → l ≠ k → u l = w l) ∧ u i = a ∧ u j = b ∧ u k = c
  let g (a b c : I) : K := if h : ∃ u, P a b c u then f (Classical.choose h) else 0
  refine ⟨g, fun u hu => ?_⟩
  have h : ∃ v, P (u i) (u j) (u k) v := ⟨u, hu, rfl, rfl, rfl⟩
  have hv : u = Classical.choose h := by
    obtain ⟨hv, hi, hj, hk⟩ := Classical.choose_spec h
    ext l : 1
    by_cases hli : l = i
    · simpa only [hli] using hi.symm
    by_cases hlj : l = j
    · simpa only [hlj] using hj.symm
    by_cases hlk : l = k
    · simpa only [hlk] using hk.symm
    exact (hu _ hli hlj hlk).trans (hv _ hli hlj hlk).symm
  dsimp only [g]
  rw [dite_eq_left h, ← hv]

/-- Updating the two left sites agrees with the scalar update on the triple orbit. -/
private theorem onTriple_left (x v : I → K) (a b : K) {i j k : I} (hki : k ≠ i)
    (hkj : k ≠ j) {w : Equiv.Perm I} {f : Equiv.Perm I → K} {g : I → I → I → K}
    (h : OnTriple i j k w f g) :
    OnTriple i j k w (bondUpdate x v a b i j f) (updateLeft x v a b g) := by
  intro u hu
  have hs := h (swapWord i j u) (fun l hi hj hk => by
    rw [swapWord_of_ne _ _ _ _ hi hj, hu _ hi hj hk])
  simp only [updateLeft, updatePair, bondUpdate, h u hu, hs, swapWord_left, swapWord_right,
    swapWord_of_ne _ _ _ _ hki hkj]

/-- Updating the two right sites agrees with the scalar update on the triple orbit. -/
private theorem onTriple_right (x v : I → K) (a b : K) {i j k : I} (hij : i ≠ j)
    (hik : i ≠ k) {w : Equiv.Perm I} {f : Equiv.Perm I → K} {g : I → I → I → K}
    (h : OnTriple i j k w f g) :
    OnTriple i j k w (bondUpdate x v a b j k f) (updateRight x v a b g) := by
  intro u hu
  have hs := h (swapWord j k u) (fun l hi hj hk => by
    rw [swapWord_of_ne _ _ _ _ hj hk, hu _ hi hj hk])
  simp only [updateRight, updatePair, bondUpdate, h u hu, hs, swapWord_left, swapWord_right,
    swapWord_of_ne _ _ _ _ hij hik]

/-- The three-site braid identity for full permutation vectors. -/
theorem bondUpdate_braid (x v : I → K) (a b c : K) (i j k : I) (f : Equiv.Perm I → K)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hx : ∀ l, 1 + x l * a ≠ 0 ∧ 1 + x l * b ≠ 0 ∧ 1 + x l * c ≠ 0)
    (hv : ∀ l, 1 - v l * a ≠ 0 ∧ 1 - v l * b ≠ 0 ∧ 1 - v l * c ≠ 0) :
    bondUpdate x v b c j k (bondUpdate x v a c i j (bondUpdate x v a b j k f)) =
      bondUpdate x v a b i j (bondUpdate x v a c j k (bondUpdate x v b c i j f)) := by
  funext w
  obtain ⟨g, hg⟩ := exists_onTriple i j k w f
  have left (a b : K) {f g} (h : OnTriple i j k w f g) :=
    onTriple_left x v a b hik.symm hjk.symm h
  have right (a b : K) {f g} (h : OnTriple i j k w f g) :=
    onTriple_right x v a b hij hik h
  rw [right b c (left a c (right a b hg)) w (fun _ _ _ _ => rfl),
    left a b (right a c (left b c hg)) w (fun _ _ _ _ => rfl)]
  exact update_braid x v a b c g (w i) (w j) (w k) (w.injective.ne hij) (w.injective.ne hjk)
    (w.injective.ne hik) hx hv

/-- A homomorphism of fields transports a local update entrywise. -/
theorem map_bondUpdate {E : Type*} [Field E] (S : K →+* E)
    (x v : I → K) (a b : K) (i j : I) (f : Equiv.Perm I → K) (w : Equiv.Perm I) :
    S (bondUpdate x v a b i j f w) =
      bondUpdate (S ∘ x) (S ∘ v) (S a) (S b) i j (S ∘ f) w := by
  simp only [bondUpdate, apply_ite S, map_mul, map_add, map_sub, map_one, keepWeight, map_div₀,
    Function.comp_apply]

/-- Reindexing a weight vector transports the two bond sites by the same permutation. -/
theorem bondUpdate_trans (p : Equiv.Perm I) (x v : I → K) (a b : K) (i j : I)
    (f : Equiv.Perm I → K) (w : Equiv.Perm I) :
    bondUpdate x v a b i j (fun u => f (p.trans u)) w =
      bondUpdate x v a b (p.symm i) (p.symm j) f (p.trans w) := by
  have he : p.trans (swapWord i j w) = swapWord (p.symm i) (p.symm j) (p.trans w) := by
    change p.trans ((Equiv.swap i j).trans w) = _
    rw [← Equiv.trans_assoc, show p.trans (Equiv.swap i j) =
      (Equiv.swap (p.symm i) (p.symm j)).trans p from by
        have h := congrArg (fun e : Equiv.Perm I => e.trans p) (p.trans_swap_trans_symm i j)
        simpa only [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl] using h]
    rfl
  simp only [bondUpdate, Equiv.trans_apply, Equiv.apply_symm_apply, he]

end TasepSchubert.Exchange
