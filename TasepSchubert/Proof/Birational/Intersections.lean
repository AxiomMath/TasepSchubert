/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The generic intersection recurrence

In a flag step, a new line can be chosen to avoid finitely many proper subspaces over an
infinite field. The dimension of each intersection then increases only when forced by the
ambient dimension. This is the linear algebra underlying Equation (5.2) of the paper.
-/

public section

namespace TasepSchubert.Birational

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Choose a point in `B` outside each proper subspace of `B` in a finite list. -/
theorem exists_avoiding [Infinite K] {ι : Type*} [Finite ι] (B : Submodule K V)
    (S : ι → Submodule K V) (hS : ∀ i, S i < B) :
    ∃ v ∈ B, ∀ i, v ∉ S i := by
  classical
  let := Fintype.ofFinite ι
  let T := fun i ↦ (S i).comap B.subtype
  have hT (i : ι) : T i ≠ ⊤ := by
    intro h
    apply (hS i).not_ge
    intro v hv
    have hv' : (⟨v, hv⟩ : B) ∈ T i := by rw [h]; exact mem_top
    exact hv'
  have h := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ T hT (by simp)
  have hne : (⋃ i ∈ (Finset.univ : Finset ι), (T i : Set B)) ≠ Set.univ := h.ne
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  exact ⟨v, v.property, fun i hi ↦ hv (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩

/-- Adjoining a vector outside `A + C` does not increase the intersection with `C`. -/
private theorem sup_span_inf_eq {A C : Submodule K V} {v : V} (hv : v ∉ A ⊔ C) :
    (A ⊔ K ∙ v) ⊓ C = A ⊓ C := by
  apply le_antisymm _ (inf_le_inf_right C le_sup_left)
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx.1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
  have hb' : t • v ∈ A ⊔ C := by
    have he : t • v = x - a := eq_sub_of_add_eq' hab
    rw [he]
    exact (A ⊔ C).sub_mem ((le_sup_right : C ≤ A ⊔ C) hx.2)
      ((le_sup_left : A ≤ A ⊔ C) ha)
  have ht : t = 0 := by
    by_contra hn
    apply hv
    simpa [smul_smul, hn] using (A ⊔ C).smul_mem t⁻¹ hb'
  have hax : a = x := by simpa [ht] using hab
  exact ⟨hax ▸ ha, hx.2⟩

variable [FiniteDimensional K V]

/-- Adding the span of a vector outside a subspace increases its dimension by one. -/
theorem finrank_sup_span {A : Submodule K V} {v : V} (hv : v ∉ A) :
    finrank K (A ⊔ K ∙ v : Submodule K V) = finrank K A + 1 := by
  have hz : v ≠ 0 := fun h ↦ hv (h ▸ A.zero_mem)
  have hr : finrank K (K ∙ v : Submodule K V) = 1 := by
    simpa using (LinearEquiv.toSpanNonzeroSingleton K V v hz).finrank_eq.symm
  have hi : A ⊓ K ∙ v = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx.2
    by_cases ht : t = 0
    · simp [ht]
    · exact (hv (by simpa [smul_smul, ht] using A.smul_mem t⁻¹ hx.1)).elim
  have h := A.finrank_sup_add_finrank_inf_eq (K ∙ v)
  rw [hi, finrank_bot, add_zero, hr] at h
  exact h

/-- A one-dimensional extension realizes the smallest possible intersection dimension
simultaneously for every member of a finite family of subspaces of the ambient bound. -/
theorem exists_extension_with_minimal_intersections [Infinite K]
    {ι : Type*} [Finite ι] {A B : Submodule K V} (hAB : A < B)
    (C : ι → Submodule K V) (hC : ∀ i, C i ≤ B) :
    ∃ U : Submodule K V, A ≤ U ∧ U ≤ B ∧ finrank K U = finrank K A + 1 ∧
      ∀ i, finrank K (U ⊓ C i : Submodule K V) =
        max (finrank K (A ⊓ C i : Submodule K V))
          (finrank K A + 1 + finrank K (C i) - finrank K B) := by
  classical
  let S (i : Option ι) : Submodule K V :=
    i.elim A (fun i ↦ if A ⊔ C i = B then A else A ⊔ C i)
  have hs (i) : S i < B := by
    cases i with
    | none => exact hAB
    | some i =>
      by_cases h : A ⊔ C i = B
      · simpa [S, h] using hAB
      · simpa [S, h] using lt_of_le_of_ne (sup_le hAB.le (hC i)) h
  obtain ⟨v, hv, hvs⟩ := exists_avoiding B S hs
  have hvA : v ∉ A := hvs none
  let U := A ⊔ K ∙ v
  have hAU : A ≤ U := le_sup_left
  have hUB : U ≤ B := sup_le hAB.le (((span_singleton_le_iff_mem v B).mpr hv))
  have hd : finrank K U = finrank K A + 1 := finrank_sup_span hvA
  refine ⟨U, hAU, hUB, hd, fun i ↦ ?_⟩
  have hdim := A.finrank_sup_add_finrank_inf_eq (C i)
  by_cases he : A ⊔ C i = B
  · have he' : U ⊔ C i = B := le_antisymm (sup_le hUB (hC i))
      (he ▸ sup_le_sup_right hAU (C i))
    have h' := U.finrank_sup_add_finrank_inf_eq (C i)
    rw [he] at hdim
    rw [he', hd] at h'
    omega
  · have hva : v ∉ A ⊔ C i := by simpa [S, he] using hvs (some i)
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (sup_le hAB.le (hC i)) he)
    change finrank K ((A ⊔ K ∙ v) ⊓ C i : Submodule K V) = _
    rw [sup_span_inf_eq hva]
    omega

end TasepSchubert.Birational
