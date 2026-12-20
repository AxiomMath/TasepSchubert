/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Operators
public import TasepSchubert.Proof.Exchange.ScatteringWord
import TasepSchubert.Attr
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The linear operator of a complete scattering sweep

The parameter at the first site travels through all the other sites. After relabeling the
sites cyclically, no parameter permutation remains, and the sweep is an ordinary linear
operator. Its bond at positions `k,k+1` uses the parameters at positions `k+1,0`.
-/

@[expose] public section

namespace TasepSchubert.Exchange

variable {m : ℕ}

/-- A natural-number site index read modulo the number of sites. -/
def cyclicSite (m k : ℕ) : Fin (m + 2) := ⟨k % (m + 2), Nat.mod_lt _ (by omega)⟩

/-- Nonwrapping indices have the expected value. -/
theorem cyclicSite_val {k : ℕ} (hk : k < m + 2) : (cyclicSite m k).val = k :=
  Nat.mod_eq_of_lt hk

/-- The residues exhaust the sites. -/
@[simp] theorem cyclicSite_val_index (i : Fin (m + 2)) : cyclicSite m i.val = i :=
  Fin.ext (cyclicSite_val i.isLt)

/-- Clockwise rotation increments a cyclic site index. -/
@[simp] theorem finRotate_cyclicSite (k : ℕ) :
    finRotate (m + 2) (cyclicSite m k) = cyclicSite m (k + 1) := by
  apply Fin.ext
  rw [finRotate_apply]
  change (k % (m + 2) + 1) % (m + 2) = (k + 1) % (m + 2)
  exact Nat.mod_add_mod k (m + 2) 1

/-- The clockwise successor also increments the index. -/
@[simp] theorem nextSite_cyclicSite (k : ℕ) :
    nextSite (cyclicSite m k) = cyclicSite m (k + 1) := by
  apply Fin.ext
  change (k % (m + 2) + 1) % (m + 2) = (k + 1) % (m + 2)
  exact Nat.mod_add_mod k (m + 2) 1

/-- Sweeping across every site makes the cyclic index return to zero. -/
@[simp] theorem cyclicSite_wrap (m : ℕ) : cyclicSite m (m + 2) = cyclicSite m 0 := by
  apply Fin.ext
  simp [cyclicSite]

/-- The transposition of cyclic sites at a bond. -/
def cyclicSwap (m k : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap (cyclicSite m k) (cyclicSite m (k + 1))

/-- The parameter permutation of the first `k` bonds sends zero to `k`, and shifts
sites `1,…,k` one position left. -/
private theorem sweep_permutation_apply (k : ℕ) (hk : k ≤ m + 1) (i : Fin (m + 2)) :
    (bondString (cyclicSwap m) 0 k i).val =
      if i.val = 0 then k else if i.val ≤ k then i.val - 1 else i.val := by
  induction k with
  | zero =>
    simp only [bondString, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    have hk' : k < m + 2 := by omega
    have hk'' : k + 1 < m + 2 := by omega
    simp only [bondString, Nat.zero_add, Equiv.Perm.mul_apply, cyclicSwap]
    let t := bondString (cyclicSwap m) 0 k i
    have ht : t.val = if i.val = 0 then k else if i.val ≤ k then i.val - 1 else i.val :=
      ih (by omega)
    change ((Equiv.swap (cyclicSite m k) (cyclicSite m (k + 1))) t).val = _
    by_cases h₀ : i.val = 0
    · simp only [h₀, eq_self, ite_true] at ht ⊢
      have h : t = cyclicSite m k := Fin.ext (ht.trans (cyclicSite_val hk').symm)
      rw [h, Equiv.swap_apply_left, cyclicSite_val hk'']
    · simp only [h₀, ite_false] at ht ⊢
      by_cases hEq : i.val = k + 1
      · have hn : ¬k + 1 ≤ k := by omega
        simp only [hEq, Nat.le_refl, ite_true, hn, ite_false] at ht ⊢
        have h : t = cyclicSite m (k + 1) := Fin.ext (ht.trans (cyclicSite_val hk'').symm)
        rw [h, Equiv.swap_apply_right, cyclicSite_val hk']
        omega
      · have h₁ : t ≠ cyclicSite m k := by
          intro hh
          rw [hh, cyclicSite_val hk'] at ht
          split_ifs at ht <;> omega
        have h₂ : t ≠ cyclicSite m (k + 1) := by
          intro hh
          rw [hh, cyclicSite_val hk''] at ht
          split_ifs at ht <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, ht]
        split_ifs <;> omega

/-- The parameter permutation of the open sweep is the inverse cyclic rotation. -/
theorem sweep_permutation (m : ℕ) :
    bondString (cyclicSwap m) 0 (m + 1) = (finRotate (m + 2)).symm := by
  ext i : 1
  apply (finRotate (m + 2)).injective
  rw [Equiv.apply_symm_apply]
  have h := sweep_permutation_apply (m := m) (m + 1) le_rfl i
  apply Fin.ext
  rw [coe_finRotate]
  split_ifs at h with h₀ h₁
  · have he : bondString (cyclicSwap m) 0 (m + 1) i = Fin.last (m + 1) := Fin.ext h
    simp [he, h₀]
  · have he : bondString (cyclicSwap m) 0 (m + 1) i ≠ Fin.last (m + 1) := by
      intro he
      rw [he, Fin.val_last] at h
      omega
    rw [ite_eq_right he, h]
    omega
  · omega

/-- The semilinear operators of the successive bonds. -/
noncomputable def cyclicBond (m k : ℕ) : Function.End (SpectralVector (m + 2)) :=
  bondOp (cyclicSite m k) (cyclicSite m (k + 1))

/-- A sweep without parameter swaps, in which all right parameters are the same. -/
noncomputable def linearSweep (a : ℕ → Fin (m + 2)) (d : Fin (m + 2)) :
    ℕ → Function.End (SpectralVector (m + 2))
  | 0 => 1
  | k + 1 => localOp (cyclicSite m k) (cyclicSite m (k + 1)) (a k) d * linearSweep a d k

/-- The coefficient part of a site relabeling changes only the parameter list in a sweep. -/
theorem coefficientOp_linearSweep (s : Equiv.Perm (Fin (m + 2))) (a : ℕ → Fin (m + 2))
    (d : Fin (m + 2)) (k : ℕ) :
    coefficientOp s * linearSweep a d k = linearSweep (s ∘ a) (s d) k * coefficientOp s := by
  induction k with
  | zero => simp [linearSweep]
  | succ k ih =>
    rw [linearSweep, ← mul_assoc, coefficientOp_localOp, mul_assoc, ih,
      ← mul_assoc, linearSweep]
    rfl

/-- Only the first `k` left parameters are used by a sweep of length `k`. -/
private theorem linearSweep_congr {a b : ℕ → Fin (m + 2)} (d : Fin (m + 2)) (k : ℕ)
    (h : ∀ i < k, a i = b i) : linearSweep a d k = linearSweep b d k := by
  induction k with
  | zero => simp [linearSweep]
  | succ k ih => rw [linearSweep, linearSweep, h k (by omega), ih fun i hi => h i (by omega)]

/-- Separate the linear updates from the accumulated parameter permutation of a partial sweep. -/
theorem bondString_eq_linearSweep (k : ℕ) (hk : k ≤ m + 1) :
    bondString (cyclicBond m) 0 k =
      linearSweep (cyclicSite m) (cyclicSite m k) k *
        coefficientOp (bondString (cyclicSwap m) 0 k) := by
  induction k with
  | zero => simp [bondString, linearSweep]
  | succ k ih =>
    have hs (i : ℕ) (hi : i < k) : cyclicSwap m k (cyclicSite m i) = cyclicSite m i := by
      unfold cyclicSwap
      apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
        have h' := congrArg Fin.val h <;>
        rw [cyclicSite_val (by omega), cyclicSite_val (by omega)] at h' <;> omega
    simp only [bondString, Nat.zero_add, cyclicBond, bondOp, ih (by omega), mul_assoc,
      cyclicSwap, linearSweep]
    rw [← mul_assoc (coefficientOp _), coefficientOp_linearSweep, Equiv.swap_apply_left]
    have he : linearSweep ((cyclicSwap m k) ∘ cyclicSite m) (cyclicSite m (k + 1)) k =
        linearSweep (cyclicSite m) (cyclicSite m (k + 1)) k := linearSweep_congr _ _ hs
    unfold cyclicSwap at he
    rw [he, mul_assoc, coefficientOp_mul]

/-- The scattering operator for one complete trip around the ring. -/
noncomputable def scatteringOp (m : ℕ) : Function.End (SpectralVector (m + 2)) :=
  rotateOp (finRotate (m + 2)) * bondString (cyclicBond m) 0 (m + 1)

/-- The full scattering operator is a linear sweep followed by the rotation of the states. -/
@[tasep_schubert "lem_exchange_linear_circuit"]
theorem scatteringOp_eq_linearSweep (m : ℕ) :
    scatteringOp m = stateOp (finRotate (m + 2)) *
      linearSweep (fun k => cyclicSite m (k + 1)) (cyclicSite m 0) (m + 1) := by
  simp only [scatteringOp, rotateOp, bondString_eq_linearSweep _ le_rfl, sweep_permutation,
    mul_assoc]
  rw [← mul_assoc (coefficientOp _), coefficientOp_linearSweep, mul_assoc,
    coefficientOp_mul, show finRotate (m + 2) * (finRotate (m + 2)).symm = 1 from
      mul_inv_cancel _, coefficientOp_one, mul_one, finRotate_cyclicSite,
    cyclicSite_wrap]
  congr 1
  exact linearSweep_congr _ _ (fun i _ => finRotate_cyclicSite i)

end TasepSchubert.Exchange
