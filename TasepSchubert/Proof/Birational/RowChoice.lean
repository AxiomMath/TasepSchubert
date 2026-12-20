/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TasepSchubert.Proof.Birational.Intersections
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Choosing independent row restrictions simultaneously

For each target, use a consecutive block of rows. The dimension of the space of allowed
restrictions at a row bounds the number of previously chosen restrictions. Over an infinite
field the next row can avoid every forbidden preimage simultaneously.
-/

public section

namespace TasepSchubert.Birational

open Module Submodule

/-- The span of the row restrictions indexed by the half-open interval `[lo, hi)`. -/
@[expose] def rowSpan {K E T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup T] [Module K T] (F : E →ₗ[K] T) (X : ℕ → E) (lo hi : ℕ) :
    Submodule K T :=
  span K {v | ∃ p, lo ≤ p ∧ p < hi ∧ F (X p) = v}

/-- For every target `j`, the restrictions in its row interval span a subspace with dimension
exactly the length of the interval. The rows may have different allowed subspaces `D p`. -/
theorem exists_rows_of_finrank {K E J : Type*} [Field K] [Infinite K] [AddCommGroup E] [Module K E]
    [Finite J] {T : J → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]
    [∀ j, FiniteDimensional K (T j)] (D : ℕ → Submodule K E) (F : ∀ j, E →ₗ[K] T j)
    (lo hi : J → ℕ) (N : ℕ) (hhi : ∀ j, hi j ≤ N)
    (h : ∀ j p, lo j ≤ p → p < hi j → p + 1 - lo j ≤ finrank K ((D p).map (F j))) :
    ∃ X : ℕ → E, (∀ p, X p ∈ D p) ∧
      ∀ j, finrank K (rowSpan (F j) X (lo j) (hi j)) = hi j - lo j := by
  classical
  suffices aux : ∀ s, ∃ X : ℕ → E, (∀ p, X p ∈ D p) ∧
      ∀ j, finrank K (rowSpan (F j) X (lo j) (min s (hi j))) = min s (hi j) - lo j by
    obtain ⟨X, hx, hr⟩ := aux N
    refine ⟨X, hx, fun j ↦ ?_⟩
    have hj := hr j
    rwa [min_eq_right (hhi j)] at hj
  intro s
  induction s with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ zero_mem _, fun j ↦ ?_⟩
    rw [rowSpan, Nat.zero_min]
    simp
  | succ s ih =>
    obtain ⟨X, hx, hr⟩ := ih
    let R j := rowSpan (F j) X (lo j) (min s (hi j))
    let J' := {j // lo j ≤ s ∧ s < hi j}
    let S (j : J') := D s ⊓ (R j).comap (F j.val)
    have hS (j : J') : S j < D s := by
      apply lt_of_le_of_ne inf_le_left
      intro he
      have hle : (D s).map (F j.val) ≤ R j := by
        rw [map_le_iff_le_comap, ← he]
        exact inf_le_right
      have hk := (h j.val s j.property.1 j.property.2).trans (finrank_mono hle)
      change s + 1 - lo j.val ≤ finrank K (R j.val) at hk
      exact (show ¬ s + 1 - lo j.val ≤ s - lo j.val by omega)
        (by simpa only [R, hr, min_eq_left j.property.2.le] using hk)
    obtain ⟨v, hv, hvs⟩ := exists_avoiding (D s) S hS
    let X' := Function.update X s v
    refine ⟨X', fun p ↦ ?_, fun j ↦ ?_⟩
    · by_cases hp : p = s
      · subst p; simpa [X'] using hv
      · simpa [X', hp] using hx p
    · by_cases hj : lo j ≤ s ∧ s < hi j
      · have hs : F j v ∉ R j := fun hm ↦ hvs ⟨j, hj⟩ ⟨hv, hm⟩
        have hR : rowSpan (F j) X' (lo j) (min (s + 1) (hi j)) = R j ⊔ K ∙ F j v := by
          unfold R rowSpan
          rw [← span_union]
          congr 1
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨p, hlo, hhi', rfl⟩
            by_cases hps : p = s
            · subst p; exact Or.inr (by simp [X'])
            · exact Or.inl ⟨p, hlo, by omega, by simp [X', hps]⟩
          · rintro (⟨p, hlo, hhi', rfl⟩ | rfl)
            · exact ⟨p, hlo, by omega, by simp [X', show p ≠ s by omega]⟩
            · exact ⟨s, hj.1, by omega, by simp [X']⟩
        rw [hR, finrank_sup_span hs]
        change finrank K (rowSpan (F j) X (lo j) (min s (hi j))) + 1 = _
        rw [hr]
        omega
      · have hR : rowSpan (F j) X' (lo j) (min (s + 1) (hi j)) = R j := by
          unfold rowSpan R
          congr 1
          ext y
          simp only [Set.mem_ofPred_eq]
          constructor <;> rintro ⟨p, hlo, hhi', rfl⟩
          · exact ⟨p, hlo, by omega, by simp [X', show p ≠ s by omega]⟩
          · exact ⟨p, hlo, by omega, by simp [X', show p ≠ s by omega]⟩
        rw [hR]
        change finrank K (rowSpan (F j) X (lo j) (min s (hi j))) = _
        rw [hr]
        omega

/-- Among functionals on the ambient space that annihilate `W`, the restrictions to `B`
form the full annihilator of `B ∩ W` inside the dual of `B`. -/
theorem map_dualAnnihilator_subtype_dualMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B W : Submodule K V) :
    W.dualAnnihilator.map B.subtype.dualMap = (W.comap B.subtype).dualAnnihilator := by
  rw [← range_dualMap_mkQ_eq, ← LinearMap.range_comp, LinearMap.dualMap_comp_dualMap,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_comp, ker_mkQ]

/-- The dimension of the allowed restrictions is the codimension of the intersection in `B`. -/
theorem finrank_restricted_annihilator {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B W : Submodule K V) :
    finrank K (W.dualAnnihilator.map B.subtype.dualMap) +
      finrank K (B ⊓ W : Submodule K V) = finrank K B := by
  have hi : (W.comap B.subtype).map B.subtype = B ⊓ W := by
    rw [map_comap_subtype, inf_comm]
  rw [map_dualAnnihilator_subtype_dualMap, ← hi, finrank_map_subtype_eq, add_comm]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

end TasepSchubert.Birational
