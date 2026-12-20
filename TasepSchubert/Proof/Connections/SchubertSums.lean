/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Expansions
public import TasepSchubert.Defs.CombinatorialInputs
public import TasepSchubert.Defs.AffineGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Finite component sums give stable Schubert expansions

A single finite list of Schubert permutations, in one common size, suffices. Appending
fixed points changes neither the polynomial nor whether its index is nonidentity.
-/

public section

namespace TasepSchubert.Connections

open MvPolynomial

/-- An expression in the finite matrix character variables uses only displayed subscripts. -/
theorem uses_matrixBasis_variables {n : ℕ} (P : MvPolynomial (AffineGeometry.MatrixBasis n) ℤ) :
    UsesSchubertVariables n (AffineGeometry.matrixBasisToWeightPoly P) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_vars_rename _ P hj
  cases i with
  | inl p => have := p.isLt; change 0 < p.val + 1 ∧ p.val + 1 < n; omega
  | inr k => have := k.isLt; change 0 < k.val + 1 ∧ k.val + 1 < n; omega

/-- Appending a fixed point preserves and reflects the identity permutation. -/
private theorem appendFixed_eq_one_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    schubertAppendFixed σ = 1 ↔ σ = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro i
    have h' := congrArg (fun τ : Equiv.Perm (Fin (N + 1)) =>
      finSuccEquivLast (τ (finSuccEquivLast.symm (some i)))) h
    simpa [schubertAppendFixed, Equiv.permCongr_apply] using h'
  · rintro rfl
    ext i
    simp [schubertAppendFixed, Equiv.permCongr_apply]

/-- In the finite component sum for the ordinary weight, each product of actual rates can
be collected into a multiplicity for each pair of rate indices. -/
theorem rateProduct_of_rate_factors {n : ℕ} {α : Type} (Δ : Finset α)
    (f : α → WeightPoly) (h : ∀ a ∈ Δ, ∃ p k, (p, k) ∈ schubertRatePairs n ∧
      f a = jumpRate p k) :
    ∃ e, (∏ a ∈ Δ, f a) = schubertRateProduct n e := by
  classical
  let rate (a : ↥(schubertRatePairs n)) := jumpRate a.val.1 a.val.2
  apply (Submonoid.mem_closure_range_iff_of_fintype (f := rate)).mp
  apply Submonoid.prod_mem
  intro a ha
  obtain ⟨p, k, hk, he⟩ := h a ha
  rw [he]
  exact Submonoid.subset_closure ⟨⟨(p, k), hk⟩, rfl⟩

/-- A common-size finite sum of ordinary component contributions gives the stable expansion
required in Theorem 2.1(ii). The only stability input is appending a fixed point. -/
theorem doubleSchubertRatePositive_of_sum
    (hstable : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)),
      doubleSchubert (schubertAppendFixed σ) = doubleSchubert σ)
    {ι : Type} [Fintype ι] {n D : ℕ} {b : Prop} (f : WeightPoly)
    (σ : ι → Equiv.Perm (Fin D)) (m : ι → ℕ) (e : ι → ↥(schubertRatePairs n) → ℕ)
    (hvars : ∀ j, UsesSchubertVariables n (doubleSchubert (σ j)))
    (hne : ∀ j, b ∨ σ j ≠ 1)
    (hf : f = ∑ j, m j • (doubleSchubert (σ j) * schubertRateProduct n (e j))) :
    DoubleSchubertRatePositive n b f := by
  classical
  refine ⟨D, fun N hN => ?_⟩
  induction N, hN using Nat.le_induction with
  | base =>
    let r := (Fintype.equivFin ι).symm
    refine ⟨_, fun j => (⟨σ (r j), hvars (r j), hne (r j)⟩, e (r j)), m ∘ r, ?_⟩
    rw [hf]
    exact (Equiv.sum_comp r _).symm
  | succ N _ ih =>
    obtain ⟨l, t, c, heq⟩ := ih
    refine ⟨l, fun j => (⟨schubertAppendFixed (t j).1.val, ?_, ?_⟩, (t j).2), c, ?_⟩
    · rw [hstable]; exact (t j).1.property.1
    · exact (t j).1.property.2.imp_right fun h h' => h ((appendFixed_eq_one_iff _).mp h')
    · simpa only [hstable] using heq

/-- A common-size finite sum of marked component contributions gives the stable site
expansion. Renaming and multiplying by the rate product are separate steps. -/
theorem hasSiteExpansion_of_sum
    (hstable : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)),
      doubleSchubert (schubertAppendFixed σ) = doubleSchubert σ)
    {ι : Type} [Fintype ι] {n D : ℕ} {w : Equiv.Perm (Fin n)} (f : SitePoly n)
    (σ : ι → Equiv.Perm (Fin D)) (m : ι → ℕ)
    (e : ι → ↥(Submonoid.closure (SiteForms n)))
    (hvars : ∀ j, UsesSchubertVariables n (doubleSchubert (σ j)))
    (hne : ∀ j, IsRotatedIdentity w ∨ σ j ≠ 1)
    (hf : f = ∑ j, m j • (C (doubleSchubert (σ j)) * (e j).val)) :
    HasSiteExpansion w f := by
  classical
  refine ⟨D, fun N hN => ?_⟩
  induction N, hN using Nat.le_induction with
  | base =>
    let r := (Fintype.equivFin ι).symm
    refine ⟨_, fun j => (⟨σ (r j), hvars (r j), hne (r j)⟩, e (r j)), m ∘ r, ?_⟩
    rw [hf]
    exact (Equiv.sum_comp r _).symm
  | succ N _ ih =>
    obtain ⟨l, t, c, heq⟩ := ih
    refine ⟨l, fun j => (⟨schubertAppendFixed (t j).1.val, ?_, ?_⟩, (t j).2), c, ?_⟩
    · rw [hstable]; exact (t j).1.property.1
    · exact (t j).1.property.2.imp_right fun h h' => h ((appendFixed_eq_one_iff _).mp h')
    · simpa only [hstable] using heq

end TasepSchubert.Connections
