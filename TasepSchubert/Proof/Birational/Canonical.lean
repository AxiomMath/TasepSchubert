/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Birational.Recovery
import TasepSchubert.Attr
import TasepSchubert.Proof.Encoding
import Mathlib.Data.List.Sort

/-!
# Recovery for the canonical move data

The move types are positive and weakly decreasing, so the widths satisfy the validity
conditions for the flag and the recovery argument applies to the canonical incidence.
-/

public section

namespace TasepSchubert.Birational

open MatrixLocus

/-- The move-type list consists of constant blocks in decreasing order. -/
private theorem decreasing_types {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (canonicalMoveTypes w).Pairwise (· ≥ ·) := by
  have hr : (List.range (n - 2)).Pairwise (· ≤ ·) := List.pairwise_lt_range.imp Nat.le_of_lt
  rw [canonicalMoveTypes, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro k _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · apply hr.reverse.imp
    intro a b hab x hx y hy
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
    exact Nat.add_le_add_right hab 1

/-- The canonical extraction widths are weakly increasing and strictly below `n - 1`. -/
theorem canonical_valid {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    (extractionData w).Valid := by
  have hmap := canonicalMoves_map_r (by omega) w
  have hdec : ((canonicalMoves w).map Move.r).Pairwise (· ≥ ·) := hmap ▸ decreasing_types w
  rw [List.pairwise_map] at hdec
  refine ⟨?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    have h := List.pairwise_iff_get.mp hdec i j hlt
    change n - 1 - ((canonicalMoves w).get i).r ≤ n - 1 - ((canonicalMoves w).get j).r
    exact Nat.sub_le_sub_left h _
  · intro i
    have hmem := List.mem_map_of_mem (f := Move.r) ((canonicalMoves w).get_mem i)
    rw [hmap] at hmem
    simp only [canonicalMoveTypes, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_replicate] at hmem
    obtain ⟨k, hk, _, he⟩ := hmem
    change n - 1 - ((canonicalMoves w).get i).r < n - 1
    omega

/-- The canonical matrix image contains a tuple over which the flag is recovered by the paper's
kernel formula. Its incidence fiber consists of just that flag. -/
@[tasep_schubert "lem_birational_canonical_recovery"]
theorem canonical_recovery_pair {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    ∃ M ∈ matrixImage w, ∃ W : Flag w,
      (M, W) ∈ incidence w ∧ (∀ W', (M, W') ∈ incidence w → W' = W) ∧
      ∀ j : Fin (moveNumber w),
        W.space j.succ = recoverySpace M (n - 1 - (extractionData w).d j) (flagBound W j) := by
  let a := extractionData w
  obtain ⟨M, W, hinc, hrec⟩ := exists_recovery_pair a (canonical_valid hn w)
  exact ⟨M, ⟨(M, W), hinc, rfl⟩, W, hinc,
    fun _ hW' ↦ flag_unique_of_recovery a hrec hW', hrec⟩

end TasepSchubert.Birational
