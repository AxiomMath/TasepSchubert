/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.MatrixLocus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Fin
import TasepSchubert.Defs.Incidence
import TasepSchubert.Defs.Moves
import TasepSchubert.Proof.Encoding

/-! # Dimension count for the vector coordinates at a marked site -/

public section

namespace TasepSchubert.Geometry

open MatrixLocus
open scoped BigOperators

/-- A legal move takes the last letter of a word that fixes its first letter. -/
private theorem canonicalMoves_avoid_first {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n))
    (hw : FixesPrefix 1 w) :
    ∀ x ∈ canonicalMoves w, x.h ≠ ⟨0, by omega⟩ := by
  refine canonicalMoves_induction (by omega)
    (fun v => ∀ x ∈ canonicalMoves v, x.h ≠ ⟨0, by omega⟩) ?_ ?_ w hw
  · simp [canonicalMoves_refl]
  · intro v r hr hrn hv hlast ih x hx
    rw [canonicalMoves_move hr hrn hv hlast] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton] at hx
      subst x
      intro he
      have hz : v ⟨0, by omega⟩ = ⟨0, by omega⟩ := hv _ (by omega)
      have he' := congrArg Fin.val (v.injective (he.trans hz.symm))
      change n - 1 = 0 at he'
      omega

/-- Neither a move nor a strict suffix contributes to the first label. -/
theorem siteMultiplicity_first {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (c : Fin n) :
    siteMultiplicity w (movedLabel w) c ⟨0, by omega⟩ = 0 := by
  have hfix := (fixesPrefix_one_iff (by omega) w).2 hw
  have hempty : (Finset.univ.filter fun j => movedLabel w j = ⟨0, by omega⟩) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ =>
      canonicalMoves_avoid_first hn w hfix _ ((canonicalMoves w).get_mem j)
  have hsymm : w.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := hfix.symm _ (Nat.zero_lt_succ 0)
  have hnot : ¬ c < w.symm ⟨0, by omega⟩ := by
    rw [hsymm]
    exact Nat.not_lt_zero _
  simp [siteMultiplicity, hempty, hnot]

/-- In the sum over labels, each move and each strict suffix position is counted once. -/
private theorem sum_siteMultiplicity {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n) :
    ∑ h : Fin n, siteMultiplicity w (movedLabel w) c h =
      moveNumber w + (n - (c.val + 1)) := by
  unfold siteMultiplicity
  rw [Finset.sum_add_distrib]
  congr 1
  · simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (movedLabel w)
  · rw [Equiv.sum_comp w.symm (fun i : Fin n => if c < i then 1 else 0), ← Finset.card_filter]
    have h : (Finset.univ.filter fun i : Fin n => c < i) = Finset.Ioi c := by
      ext i
      simp
    rw [h, Fin.card_Ioi]
    omega

/-- Each move and each strict suffix position contributes one coordinate to the site vector. -/
@[tasep_schubert "lem_geometry_site_card"]
theorem card_siteVectorCoordinate {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (c : Fin n) :
    Fintype.card (SiteVectorCoordinate w c) = moveNumber w + (n - (c.val + 1)) := by
  cases n with
  | zero => omega
  | succ n =>
    let μ := siteMultiplicity w (movedLabel w) c
    let H : Fin n → ℕ := fun k => μ k.castSucc.rev
    have hH (k : Fin n) : H k ≤ moveNumber w + 1 := by
      change siteMultiplicity w (movedLabel w) c k.castSucc.rev ≤ _
      unfold siteMultiplicity
      apply Nat.add_le_add
      · simpa using Finset.card_filter_le Finset.univ (fun j => movedLabel w j = k.castSucc.rev)
      · split <;> omega
    let e : SiteVectorCoordinate w c ≃ (Σ k : Fin n, Fin (H k)) :=
      { toFun := fun i => ⟨i.val.2, ⟨i.val.1.val, i.property⟩⟩
        invFun := fun i => ⟨(i.2.castLE (hH i.1), i.1), i.2.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hlast : (Fin.last n).rev = (⟨0, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp
    have hrev := Equiv.sum_comp Fin.revPerm μ
    rw [Fin.sum_univ_castSucc] at hrev
    simp only [Fin.revPerm_apply, hlast, show μ ⟨0, by omega⟩ = 0 from
      siteMultiplicity_first hn w hw c, Nat.add_zero] at hrev
    exact hrev.trans (sum_siteMultiplicity w c)

end TasepSchubert.Geometry
