/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Rotating to the representative beginning with label one -/

public section

namespace TasepSchubert.LogConcavity

/-- Every word admits a cyclic shift whose first label is one. -/
theorem exists_shift_startsWithOne {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    ∃ k : ℕ, ((finRotate n ^ k).trans w) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  let : NeZero n := ⟨by omega⟩
  let i := w.symm 0
  have hi : (finRotate n ^ i.val) (0 : Fin n) = i := by
    rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate (k := i), finCycle_apply, zero_add]
  exact ⟨i.val, (congrArg w hi).trans (w.apply_symm_apply 0)⟩

/-- Clockwise cyclic order is unchanged by advancing all three sites. -/
private theorem cyclicBetween_advance {n : ℕ} (a b c : Fin n) :
    cyclicBetween (finRotate n a) (finRotate n b) (finRotate n c) ↔ cyclicBetween a b c := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hlast (i : Fin (n + 1)) : i = Fin.last n ↔ i.val = n :=
      ⟨congrArg Fin.val, fun h => Fin.ext h⟩
    simp only [cyclicBetween, Fin.lt_def, coe_finRotate, hlast]
    repeat' first | omega | split

/-- The circular sets recording the factors of `eta` do not depend on the initial site. -/
private theorem cSet_unrotate {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) :
    cSet ((finRotate n).symm.trans w) r = cSet w r := by
  by_cases hr : 0 < r ∧ r < n
  · simp only [cSet, dite_eq_left hr, Equiv.symm_trans_apply, Equiv.symm_symm]
    congr 1
    apply Finset.filter_congr
    intro h _
    exact and_congr_right fun _ => cyclicBetween_advance _ _ _
  · simp [cSet, hr]

/-- Reading a word one site earlier leaves the rate product unchanged. -/
theorem eta_unrotate {n : ℕ} (w : Equiv.Perm (Fin n)) :
    eta ((finRotate n).symm.trans w) = eta w := by
  simp only [eta, cSet_unrotate]

/-- Reading a word any number of sites later leaves the rate product unchanged. -/
theorem eta_shift {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    eta ((finRotate n ^ k).trans w) = eta w := by
  change eta (w * finRotate n ^ k) = eta w
  induction k with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    have h := eta_unrotate (w * finRotate n ^ k * finRotate n)
    change eta (w * finRotate n ^ k * finRotate n * (finRotate n)⁻¹) = _ at h
    rw [mul_inv_cancel_right] at h
    rw [pow_succ, ← mul_assoc, ← h, ih]

end TasepSchubert.LogConcavity
