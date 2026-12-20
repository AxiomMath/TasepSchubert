/-
Copyright (c) 2026 TasepSchubert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TasepSchubert Contributors
-/
module

public import TasepSchubert.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Monotone.Basic

/-!
# Monotonicity of the rate exponents

The cyclic-order indicator for three distinct sites is an alternating sum of three
ordinary comparison indicators. Summing over consecutive labels telescopes, so changing
the upper label by one changes the exponent by a single cyclic-order indicator.
-/

open scoped BigOperators

namespace TasepSchubert

/-- The zero-based site of the one-based particle label `i`, for `1 ≤ i ≤ n`. -/
private def labelSite {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if hi : i - 1 < n then (w.symm ⟨i - 1, hi⟩).val else 0

/-- The integer indicator of an increasing pair of sites. -/
private def rise (a b : ℕ) : ℤ := if a < b then 1 else 0

/-- The comparison indicator satisfies the triangle inequality. -/
private theorem rise_le_add (a b c : ℕ) : rise a c ≤ rise a b + rise b c := by
  unfold rise
  split <;> split <;> split <;> omega

/-- When the first and last sites differ, the alternating sum detects cyclic order. -/
private theorem cycle_indicator {n : ℕ} {a b c : Fin n} (hac : a ≠ c) :
    (if cyclicBetween a b c then (1 : ℤ) else 0) =
      rise a.val b.val + rise b.val c.val - rise a.val c.val := by
  have hne : a.val ≠ c.val := fun h => hac (Fin.ext h)
  change (if (a.val < b.val ∧ b.val < c.val) ∨ (b.val < c.val ∧ c.val < a.val) ∨
      (c.val < a.val ∧ a.val < b.val) then (1 : ℤ) else 0) = _
  unfold rise
  split <;> split <;> split <;> split <;> omega

/-- Unpacking the label-to-site map in the definition of `C_r(w)`. -/
private theorem mem_cSet_iff {n : ℕ} (w : Equiv.Perm (Fin n)) {r : ℕ}
    (hr : 0 < r ∧ r < n) (h : Fin n) :
    h.val + 1 ∈ cSet w r ↔ r < h.val ∧ cyclicBetween (w.symm ⟨r, hr.2⟩) (w.symm h)
      (w.symm ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr.2⟩) := by
  simp only [cSet, dite_eq_left hr, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨?_, fun hh => ⟨h, hh, rfl⟩⟩
  rintro ⟨i, hi, he⟩
  change i.val + 1 = h.val + 1 at he
  obtain rfl : i = h := Fin.ext (by omega)
  exact hi

/-- A label counted by `C_r` is strictly greater than `r + 1`. -/
private theorem succ_lt_of_mem_cSet {n r h : ℕ} {w : Equiv.Perm (Fin n)}
    (hh : 0 < h) (hhn : h ≤ n) (hm : h ∈ cSet w r) : r + 1 < h := by
  by_cases hr : 0 < r ∧ r < n
  · let i : Fin n := ⟨h - 1, by omega⟩
    have hi : i.val + 1 = h := by dsimp [i]; omega
    rw [← hi] at hm
    have hir : r < h - 1 := ((mem_cSet_iff w hr i).mp hm).1
    omega
  · simp [cSet, hr] at hm

/-- A summand of the exponent is a cyclic-order indicator on labels `r`, `r + 1`, `h`. -/
private theorem cSet_indicator {n : ℕ} (w : Equiv.Perm (Fin n)) {r h : ℕ}
    (hr : 0 < r) (hrh : r < h) (hhn : h ≤ n) :
    (if h ∈ cSet w r then (1 : ℤ) else 0) =
      rise (labelSite w r) (labelSite w (r + 1)) +
        (rise (labelSite w (r + 1)) (labelSite w h) - rise (labelSite w r) (labelSite w h)) := by
  have hrn : 0 < r ∧ r < n := ⟨hr, by omega⟩
  have hra : r - 1 < n := by omega
  have hha : h - 1 < n := by omega
  let a := w.symm ⟨r - 1, hra⟩
  let b := w.symm ⟨r, hrn.2⟩
  let c := w.symm ⟨h - 1, hha⟩
  have hac : a ≠ c := by
    intro heq
    have hv := congrArg Fin.val (w.symm.injective heq)
    change r - 1 = h - 1 at hv
    omega
  have hmem : h ∈ cSet w r ↔ cyclicBetween a b c := by
    have hh : (⟨h - 1, hha⟩ : Fin n).val + 1 = h := by dsimp; omega
    by_cases hh' : r + 1 = h
    · have hbc : b = c := congrArg w.symm (Fin.ext (by
        change r = h - 1
        omega))
      have hnmem : h ∉ cSet w r := fun hm => by
        have hrs := succ_lt_of_mem_cSet (by omega) hhn hm
        omega
      simpa [hnmem, ← hbc, cyclicBetween] using (fun hba : b < a => hba.le)
    · rw [← hh, mem_cSet_iff w hrn]
      have hlt : r < h - 1 := by omega
      change r < h - 1 ∧ cyclicBetween b c a ↔ cyclicBetween a b c
      rw [and_iff_right hlt]
      unfold cyclicBetween
      tauto
  simp only [hmem, labelSite, dite_eq_left hra, dite_eq_left hha, Nat.add_sub_cancel,
    dite_eq_left hrn.2]
  change (if cyclicBetween a b c then (1 : ℤ) else 0) =
    rise a.val b.val + (rise b.val c.val - rise a.val c.val)
  rw [cycle_indicator hac, add_sub_assoc]

/-- After telescoping, the exponent is a sum of consecutive comparisons minus one endpoint term. -/
private theorem etaExponent_formula {n : ℕ} (w : Equiv.Perm (Fin n)) {p k : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hpk : p + k ≤ n) :
    let h := n + 1 - k
    (etaExponent w p k : ℤ) =
      (∑ r ∈ Finset.Ico p h, rise (labelSite w r) (labelSite w (r + 1))) -
        rise (labelSite w p) (labelSite w h) := by
  let h := n + 1 - k
  change (etaExponent w p k : ℤ) = _
  have hph : p < h := by dsimp [h]; omega
  have hhn : h ≤ n := by dsimp [h]; omega
  have hfilter : ((Finset.Icc p (n - 2)).filter fun r => h ∈ cSet w r) =
      ((Finset.Ico p h).filter fun r => h ∈ cSet w r) := by
    ext r
    by_cases hm : h ∈ cSet w r
    · have hrs := succ_lt_of_mem_cSet (by omega) hhn hm
      have hrn : r ≤ n - 2 := by omega
      have hrh : r < h := by omega
      simp [hm, hrn, hrh]
    · simp [hm]
  have hv : 0 < p ∧ 0 < k ∧ p + k ≤ n := ⟨hp, hk, hpk⟩
  simp only [etaExponent, ite_eq_left hv]
  change ((Finset.filter (fun r => h ∈ cSet w r) (Finset.Icc p (n - 2))).card : ℤ) =
    (∑ r ∈ Finset.Ico p h, rise (labelSite w r) (labelSite w (r + 1))) -
      rise (labelSite w p) (labelSite w h)
  rw [hfilter, Finset.natCast_card_filter]
  calc
    _ = ∑ r ∈ Finset.Ico p h, (rise (labelSite w r) (labelSite w (r + 1)) +
          (rise (labelSite w (r + 1)) (labelSite w h) -
            rise (labelSite w r) (labelSite w h))) := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hpr, hrh⟩ := Finset.mem_Ico.mp hr
      exact cSet_indicator w (by omega) hrh hhn
    _ = _ := by
      rw [Finset.sum_add_distrib,
        Finset.sum_Ico_sub (fun r => rise (labelSite w r) (labelSite w h)) hph.le]
      have hz : rise (labelSite w h) (labelSite w h) = 0 := by simp [rise]
      simp only [hz, sub_eq_add_neg, zero_add]

/-- Raising the second subscript by one removes a nonnegative cyclic-order contribution. -/
private theorem etaExponent_succ_right_le {n : ℕ} (w : Equiv.Perm (Fin n))
    {p k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    etaExponent w p (k + 1) ≤ etaExponent w p k := by
  by_cases hpk : p + (k + 1) ≤ n
  · have hsmall := etaExponent_formula w hp (show 0 < k + 1 by omega) hpk
    have hlarge := etaExponent_formula w hp hk (show p + k ≤ n by omega)
    dsimp only at hsmall hlarge
    let h := n + 1 - (k + 1)
    have hh : n + 1 - k = h + 1 := by dsimp [h]; omega
    have hph : p ≤ h := by dsimp [h]; omega
    rw [hh, Finset.sum_Ico_succ_top hph] at hlarge
    have := rise_le_add (labelSite w p) (labelSite w h) (labelSite w (h + 1))
    change (etaExponent w p (k + 1) : ℤ) =
      (∑ r ∈ Finset.Ico p h, rise (labelSite w r) (labelSite w (r + 1))) -
        rise (labelSite w p) (labelSite w h) at hsmall
    omega
  · simp [etaExponent, hpk]

/-- Increasing the particle subscript restricts the interval of indices counted by `η`. -/
public theorem etaExponent_antitone_first {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    AntitoneOn (fun p => etaExponent w p k) (Set.Ici 1) := by
  intro p hp q _ hpq
  change 1 ≤ p at hp
  by_cases hqk : 0 < q ∧ 0 < k ∧ q + k ≤ n
  · have hpk : 0 < p ∧ 0 < k ∧ p + k ≤ n := ⟨by omega, hqk.2.1, by omega⟩
    simp only [etaExponent, ite_eq_left hqk, ite_eq_left hpk]
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    obtain ⟨⟨hqr, hrn⟩, hm⟩ := hr
    exact ⟨⟨hpq.trans hqr, hrn⟩, hm⟩
  · simp [etaExponent, hqk]

/-- The multiplicity of `x_p + u_k` in `η_w` is weakly decreasing in each positive
subscript separately (Lemma 4.4). -/
public theorem eta_monotonicity {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∀ k : ℕ, AntitoneOn (fun p => etaExponent w p k) (Set.Ici 1)) ∧
    (∀ p : ℕ, AntitoneOn (etaExponent w p) (Set.Ici 1)) := by
  refine ⟨etaExponent_antitone_first w, ?_⟩
  intro p
  by_cases hp : 0 < p
  · exact antitoneOn_nat_Ici_of_succ_le fun k hk => etaExponent_succ_right_le w hp (by omega)
  · have hp0 : p = 0 := by omega
    simp [hp0, etaExponent, AntitoneOn]

end TasepSchubert
