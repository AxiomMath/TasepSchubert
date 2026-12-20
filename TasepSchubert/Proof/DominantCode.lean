/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.CombinatorialInputs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic

/-!
# Adjacent interchanges in a Lehmer diagram

At the first ascent of a dominant word the two rows have equal length. Interchanging the
entries adds a single box to the first row and leaves the diagram weakly decreasing.
-/

public section

namespace TasepSchubert

open Finset

variable {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n)

/-- At an ascent every inversion in the first row has its counterpart in the second row. -/
theorem lehmerCode_le_of_ascent (ha : σ i.castSucc < σ i.succ) :
    schubertLehmerCode σ i.castSucc ≤ schubertLehmerCode σ i.succ := by
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  have h : j ≠ i.succ := fun he => (not_lt_of_ge ha.le) (he ▸ hj.2)
  exact ⟨lt_of_le_of_ne (Fin.le_def.mpr (show i.val + 1 ≤ j.val from hj.1)) h.symm,
    lt_trans hj.2 ha⟩

/-- At a descent the second row and the inversion formed by the two entries fit in the
first row. -/
theorem lehmerCode_lt_of_descent (ha : σ i.succ < σ i.castSucc) :
    schubertLehmerCode σ i.succ < schubertLehmerCode σ i.castSucc := by
  apply card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨lt_trans i.castSucc_lt_succ hj.1, lt_trans hj.2 ha⟩
  · exact ⟨i.succ, by simp [i.castSucc_lt_succ, ha], by simp⟩

/-- Away from the two rows, an adjacent interchange simply permutes the inversion partners. -/
theorem lehmerCode_swap_other (j : Fin (n + 1)) (hj : j ≠ i.castSucc) (hj' : j ≠ i.succ) :
    schubertLehmerCode (σ * Equiv.swap i.castSucc i.succ) j = schubertLehmerCode σ j := by
  apply card_equiv (Equiv.swap i.castSucc i.succ)
  intro k
  simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hj hj']
  apply and_congr_left
  intro _
  by_cases hk : k = i.castSucc
  · subst k
    rw [Equiv.swap_apply_left]
    change j.val < i.val ↔ j.val < i.val + 1
    have h : j.val ≠ i.val := fun e => hj (Fin.ext e)
    omega
  by_cases hk' : k = i.succ
  · subst k
    rw [Equiv.swap_apply_right]
    change j.val < i.val + 1 ↔ j.val < i.val
    have h : j.val ≠ i.val := fun e => hj (Fin.ext e)
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hk hk']

/-- At an ascent, the second row after the swap is the former first row. -/
theorem lehmerCode_swap_right (ha : σ i.castSucc < σ i.succ) :
    schubertLehmerCode (σ * Equiv.swap i.castSucc i.succ) i.succ =
      schubertLehmerCode σ i.castSucc := by
  apply congrArg Finset.card
  ext j
  simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  by_cases h : j = i.castSucc
  · subst j
    simp [i.castSucc_lt_succ.not_gt]
  by_cases h' : j = i.succ
  · subst j
    simp [ha.not_gt]
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  apply and_congr_left
  intro _
  simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h' ⊢
  omega

/-- At an ascent the former second row moves up and acquires the newly created inversion. -/
theorem lehmerCode_swap_left (ha : σ i.castSucc < σ i.succ) :
    schubertLehmerCode (σ * Equiv.swap i.castSucc i.succ) i.castSucc =
      schubertLehmerCode σ i.succ + 1 := by
  have hset : (univ.filter fun j => i.castSucc < j ∧
      (σ * Equiv.swap i.castSucc i.succ) j < (σ * Equiv.swap i.castSucc i.succ) i.castSucc) =
      insert i.succ (univ.filter fun j => i.succ < j ∧ σ j < σ i.succ) := by
    ext j
    simp only [mem_filter, mem_insert, mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left]
    by_cases h : j = i.castSucc
    · subst j
      simp [i.castSucc_lt_succ.ne, i.castSucc_lt_succ.not_gt]
    by_cases h' : j = i.succ
    · subst j
      simp [ha, i.castSucc_lt_succ]
    simp only [Equiv.swap_apply_of_ne_of_ne h h', h', false_or]
    apply and_congr_left
    intro _
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h' ⊢
    omega
  unfold schubertLehmerCode
  rw [hset, card_insert_of_notMem (by simp)]

/-- On a dominant word, swapping an ascent adds exactly one box in its first row. -/
theorem lehmerCode_swap_ascent_dominant (hd : Antitone (schubertLehmerCode σ))
    (ha : σ i.castSucc < σ i.succ) (j : Fin (n + 1)) :
    schubertLehmerCode (σ * Equiv.swap i.castSucc i.succ) j =
      schubertLehmerCode σ j + if j = i.castSucc then 1 else 0 := by
  have he := (lehmerCode_le_of_ascent σ i ha).antisymm (hd i.castSucc_lt_succ.le)
  by_cases h : j = i.castSucc
  · simpa [h, he] using lehmerCode_swap_left σ i ha
  by_cases h' : j = i.succ
  · simpa [h', i.castSucc_lt_succ.ne', he] using (lehmerCode_swap_right σ i ha)
  simpa [h] using lehmerCode_swap_other σ i j h h'

/-- Swapping the first ascent in a dominant word preserves dominance. -/
theorem lehmerCode_antitone_swap_first (hd : Antitone (schubertLehmerCode σ))
    (ha : σ i.castSucc < σ i.succ) (hmin : ∀ j < i, ¬ σ j.castSucc < σ j.succ) :
    Antitone (schubertLehmerCode (σ * Equiv.swap i.castSucc i.succ)) := by
  intro j k hjk
  simp only [lehmerCode_swap_ascent_dominant σ i hd ha]
  split_ifs with hk hj hj
  · simp [hk, hj]
  · subst k
    have hji : j.val < i.val := lt_of_le_of_ne hjk (fun h => hj (le_antisymm hjk h.ge))
    let a : Fin n := ⟨j.val, hji.trans i.isLt⟩
    have hne := σ.injective.ne a.castSucc_lt_succ.ne
    have hdesc : σ a.succ < σ a.castSucc :=
      lt_of_le_of_ne (le_of_not_gt (hmin a hji)) hne.symm
    have hlt := lehmerCode_lt_of_descent σ a hdesc
    have hb : a.succ ≤ i.castSucc := hji
    exact (hd hb).trans_lt hlt
  · exact (hd hjk).trans (Nat.le_add_right _ _)
  · simpa using hd hjk

end TasepSchubert
