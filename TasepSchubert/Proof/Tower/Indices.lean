/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Moves
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin

/-!
# The active interval in a tower step

For arbitrary nondecreasing widths (not only move schedules), the still-active columns
are a final interval of the previous columns. This determines the flag quotients that
remain in the numerator of the inverse Chern polynomial of the next bundle.
-/

public section

namespace TasepSchubert.Tower

open Finset

variable {n m : ℕ} (A : ExtractionData n m)

/-- A column is active at `j` exactly when it belongs to `[λⱼ, j)` in zero-based indices. -/
theorem mem_I_iff (hm : Monotone A.b) (i j : Fin m) :
    i ∈ A.I j ↔ A.lambda j ≤ i.val ∧ i < j := by
  have hmem (k : Fin m) : k ∈ A.I j ↔ k < j ∧ j.val ≤ k.val + A.b k := by
    simp [ExtractionData.I]
  constructor
  · intro hi
    obtain ⟨hij, hiw⟩ := (hmem i).mp hi
    have hsub : Ico i j ⊆ A.I j := by
      intro k hk
      obtain ⟨hik, hkj⟩ := mem_Ico.mp hk
      exact (hmem k).mpr ⟨hkj, hiw.trans (Nat.add_le_add hik (hm hik))⟩
    have hc := card_le_card hsub
    rw [Fin.card_Ico] at hc
    exact ⟨by unfold ExtractionData.lambda ExtractionData.d; omega, hij⟩
  · rintro ⟨hlam, hij⟩
    by_contra hi
    have he : i.val + A.b i < j.val := lt_of_not_ge (fun h => hi ((hmem i).mpr ⟨hij, h⟩))
    have hsub : A.I j ⊆ Ioo i j := by
      intro k hk
      obtain ⟨hkj, hw⟩ := (hmem k).mp hk
      refine mem_Ioo.mpr ⟨lt_of_not_ge (fun hki => ?_), hkj⟩
      exact he.not_ge (hw.trans (Nat.add_le_add hki (hm hki)))
    have hc := card_le_card hsub
    rw [Fin.card_Ioo] at hc
    change j.val - (A.I j).card ≤ i.val at hlam
    change i.val < j.val at hij
    omega

/-- Only strictly earlier columns can contribute to the incoming count. -/
theorem incoming_le_index (j : Fin m) : A.d j ≤ j.val := by
  rw [← Fin.card_Iio j]
  apply card_le_card
  intro i hi
  exact mem_Iio.mpr (mem_filter.mp hi).2.1

/-- The number of incoming differences never exceeds the width, so the next quotient
bundle has positive rank `bⱼ + 1 - dⱼ`. -/
theorem incoming_le_width (hm : Monotone A.b) (j : Fin m) : A.d j ≤ A.b j := by
  unfold ExtractionData.d
  rw [← card_range (A.b j)]
  apply card_le_card_of_injOn (fun i : Fin m => j.val - (i.val + 1))
  · intro i hi
    change i ∈ A.I j at hi
    obtain ⟨hij, hw⟩ : i < j ∧ j.val ≤ i.val + A.b i := by
      simpa [ExtractionData.I] using hi
    have hb := hm hij.le
    change i.val < j.val at hij
    change j.val - (i.val + 1) ∈ range (A.b j)
    rw [mem_range]
    omega
  · intro i hi k hk e
    have hij := ((mem_I_iff A hm i j).mp hi).2
    have hkj := ((mem_I_iff A hm k j).mp hk).2
    apply Fin.ext
    change j.val - (i.val + 1) = j.val - (k.val + 1) at e
    change i.val < j.val at hij
    change k.val < j.val at hkj
    omega

/-- The shifted flag part of the ambient bound is nested as the tower grows. -/
theorem lambda_monotone : Monotone A.lambda := by
  intro i j hij
  have hsub : A.I j ⊆ A.I i ∪ Ico i j := by
    intro k hk
    obtain ⟨hkj, hw⟩ : k < j ∧ j.val ≤ k.val + A.b k := by
      simpa [ExtractionData.I] using hk
    by_cases hki : k < i
    · apply mem_union_left
      simpa [ExtractionData.I] using And.intro hki ((show i.val ≤ j.val from hij).trans hw)
    · exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt hki, hkj⟩)
  have hc := (card_le_card hsub).trans (card_union_le ..)
  rw [Fin.card_Ico] at hc
  change i.val ≤ j.val at hij
  unfold ExtractionData.lambda ExtractionData.d
  omega

/-- Shifting an active column forward by `j-i` embeds the active set at `i` in that at `j`.
In particular the first flag used to define the bilinear-form conditions shrinks by stage. -/
theorem incoming_monotone (hm : Monotone A.b) : Monotone A.d := by
  intro i j hij
  change (A.I i).card ≤ (A.I j).card
  let f (k : A.I i) : A.I j := by
    obtain ⟨hki, hw⟩ : k.val < i ∧ i.val ≤ k.val.val + A.b k.val := by
      simpa [ExtractionData.I] using k.property
    have h₁ : k.val.val < i.val := hki
    have h₂ : i.val ≤ j.val := hij
    let l : Fin m := ⟨k.val.val + (j.val - i.val), by have := j.isLt; omega⟩
    have hkl : k.val ≤ l := Nat.le_add_right ..
    have hb := hm hkl
    refine ⟨l, ?_⟩
    simp only [ExtractionData.I, mem_filter, mem_univ, true_and]
    constructor
    · change k.val.val + (j.val - i.val) < j.val
      omega
    · change j.val ≤ k.val.val + (j.val - i.val) + A.b l
      omega
  apply card_le_card_of_injective (f := f)
  intro k l e
  apply Subtype.ext
  apply Fin.ext
  have h := congrArg (fun t : A.I j => t.val.val) e
  change k.val.val + (j.val - i.val) = l.val.val + (j.val - i.val) at h
  omega

end TasepSchubert.Tower
