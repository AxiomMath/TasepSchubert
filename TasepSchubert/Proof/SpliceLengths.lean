/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Splice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import TasepSchubert.Defs.Moves

/-!
# Lengths under insertion

Appending one column extends each earlier row by a single site unless it was full.
-/

public section

namespace TasepSchubert.SpectralProof

/-- All endpoint and site-cutoff updates under insertion. -/
@[tasep_schubert "lem_coeff_lengths"]
theorem spliceLengths {n m : ℕ} (t : Fin m → ℕ) (r : Fin n) (hr : 0 < r.val)
    (ht : ∀ i, r.val ≤ t i ∧ t i < n) :
    let a := ExtractionData.ofTypes n t
    let b := ExtractionData.ofTypes n (snoc t r.val)
    (∀ i : Fin m, b.L i.castSucc = min n (a.L i + 1)) ∧
      (∀ i, i ∈ active n t ↔ a.L i < n) ∧ b.L (Fin.last m) = r.val + 1 ∧
      (active n t).card ≤ n - 1 ∧ a.p ⟨n - 1, by omega⟩ = n - 1 - (active n t).card ∧
      (∀ c : Fin n, c ≤ r → a.p c = c.val ∧ b.p c = c.val) ∧
      ∀ c : Fin n, r < c → b.p c = a.p ⟨c.val - 1, by have := c.isLt; omega⟩ := by
  intro a b
  have hrn := r.isLt
  have haL (i : Fin m) : a.L i = min n (t i + 1 + (m - (i.val + 1))) := by
    simp only [a, ExtractionData.L, ExtractionData.r, ExtractionData.ofTypes]
    have h := (ht i).2
    omega
  have hExtend (i : Fin m) : b.L i.castSucc = min n (a.L i + 1) := by
    rw [haL]
    simp only [b, ExtractionData.L, ExtractionData.r, ExtractionData.ofTypes,
      snoc, Fin.snoc_castSucc, Fin.val_castSucc]
    have hi := i.isLt
    have h := (ht i).2
    omega
  have hActive (i : Fin m) : i ∈ active n t ↔ a.L i < n := by
    rw [haL]
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := i.isLt
    omega
  have hLast : b.L (Fin.last m) = r.val + 1 := by
    simp only [b, ExtractionData.L, ExtractionData.r, ExtractionData.ofTypes,
      snoc, Fin.snoc_last, Fin.val_last]
    omega
  have hBound : (active n t).card ≤ n - 1 := by
    -- The zero-based distances from the new column are distinct and less than `n - 1`.
    rw [← Finset.card_range (n - 1)]
    apply Finset.card_le_card_of_injOn (fun i => m - (i.val + 1))
    · intro i hi
      change m - (i.val + 1) ∈ Finset.range (n - 1)
      change i ∈ active n t at hi
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      have hil := i.isLt
      omega
    · intro i _ j _ hij
      apply Fin.ext
      change m - (i.val + 1) = m - (j.val + 1) at hij
      have hi := i.isLt
      have hj := j.isLt
      omega
  refine ⟨hExtend, hActive, hLast, hBound, ?_, ?_, ?_⟩
  · let z : Fin n := ⟨n - 1, by omega⟩
    have hSet : active n t = Finset.univ.filter (fun i => a.L i < n) := by
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hActive i
    have hCount : (active n t).card + a.q z = m := by
      rw [hSet]
      simpa only [ExtractionData.q, z, Nat.sub_add_cancel (show 1 ≤ n by omega),
        Nat.not_lt, Finset.card_fin] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => a.L i < n))
    change n - 1 + a.q z - m = n - 1 - (active n t).card
    omega
  · intro c hc
    have hOld (i : Fin m) : r.val + 1 ≤ a.L i := by
      rw [haL]
      have h := (ht i).1
      omega
    have hNew (i : Fin (m + 1)) : r.val + 1 ≤ b.L i := by
      refine Fin.lastCases hLast.ge (fun j => ?_) i
      rw [hExtend]
      have h := hOld j
      omega
    have hc' : c.val + 1 ≤ r.val + 1 := Nat.succ_le_succ hc
    have hqa : a.q c = m := by
      rw [ExtractionData.q, Finset.filter_true_of_mem (fun i _ => hc'.trans (hOld i)),
        Finset.card_fin]
    have hqb : b.q c = m + 1 := by
      rw [ExtractionData.q, Finset.filter_true_of_mem (fun i _ => hc'.trans (hNew i)),
        Finset.card_fin]
    simp [ExtractionData.p, hqa, hqb]
  · intro c hc
    have hrc : r.val < c.val := hc
    let prev : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
    have hNotLast : ¬ c.val + 1 ≤ b.L (Fin.last m) := by rw [hLast]; omega
    have hReaches (i : Fin m) : c.val + 1 ≤ b.L i.castSucc ↔ prev.val + 1 ≤ a.L i := by
      rw [hExtend]
      have := c.isLt
      change c.val + 1 ≤ min n (a.L i + 1) ↔ c.val - 1 + 1 ≤ a.L i
      omega
    have hShift : b.q c = a.q prev := by
      rw [ExtractionData.q, ExtractionData.q, Fin.univ_castSuccEmb m,
        Finset.filter_cons_of_neg (fun j => c.val + 1 ≤ b.L j) _ _ _ hNotLast,
        Finset.filter_map, Finset.card_map]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => hReaches i)
    change c.val + b.q c - (m + 1) = c.val - 1 + a.q prev - m
    rw [hShift]
    omega

end TasepSchubert.SpectralProof
