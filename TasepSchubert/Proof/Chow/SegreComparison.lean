/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import TasepSchubert.Proof.Chow.FirstChernTransport
import TasepSchubert.Proof.Chow.Generators
import TasepSchubert.Proof.Chow.IsoPush
import TasepSchubert.Proof.Chow.ProjectiveComparison
import TasepSchubert.Proof.Chow.PushComposition
import TasepSchubert.Proof.Chow.TowerOperators

/-!
# Independence of the projective witnesses for Segre and Chern operators

The representative of the bundle of lines over each integral generator is unique up to
isomorphism preserving the tautological inclusion. Proper pushforward and all first-Chern
powers commute with this change of presentation. Thus each Segre operator is uniquely
determined on integral generators; its inverse Chern series is then unique degree by degree.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory

universe u

/-- The choice of representing bundle, tautological operator and cycle push in the definition
of a Segre operator has no effect on its value on Chow homology. -/
theorem IsSegreOperator.unique {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    {s : X ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType s] {E : X.Modules} {r k : ℕ}
    {C D : AddMonoid.End (Group X)} (hC : IsSegreOperator s E r k C)
    (hD : IsSegreOperator s E r k D) : C = D := by
  obtain ⟨_, h₁⟩ := hC
  obtain ⟨_, h₂⟩ := hD
  by_cases hr : r = 0
  · simp only [hr, ite_true] at h₁ h₂
    exact h₁.trans h₂.symm
  simp only [ite_eq_right hr] at h₁ h₂
  apply hom_ext_subvarieties
  intro Z i hi hZ
  obtain ⟨P, _, _, p, hp, L, j, c, u, hP, hc, hu, hU⟩ := h₁ Z i
  obtain ⟨Q, _, _, q, hq, M, l, d, v, hQ, hd, hv, hV⟩ := h₂ Z i
  obtain ⟨e, h, b, _⟩ := hP.exists_iso hQ
  have he : e.hom ≫ (q ≫ i) = p ≫ i := by rw [← Category.assoc, h]
  have hop : u = v.comp (pushIso e) := by
    apply hu.unique
    have hcomp := hv.comp s (isProperPushforwardOperator_iso ((q ≫ i) ≫ s) e)
    simpa only [he] using hcomp
  have hpow (t : ℕ) (a : Group P) :
      pushIso e (((-c) ^ t) a) = ((-d) ^ t) (pushIso e a) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', pow_succ']
      change pushIso e (-c (((-c) ^ t) a)) = -d (((-d) ^ t) (pushIso e a))
      rw [map_neg, firstChern_pushIso e b hc hd, ih]
  refine hU.trans (Eq.trans ?_ hV.symm)
  have hfund := subvarietyClass_of_iso (𝟙 P ≫ e.hom) (𝟙 Q) e (by simp)
  rw [hop, AddMonoidHom.comp_apply, hpow, pushIso_subvarietyClass, hfund]

/-- A Segre family with constant coefficient one has at most one inverse Chern family,
without any commutativity assumption on the ring of operators. -/
theorem AreInverseChernSegre.unique_left {X : Scheme.{u}} [IsNoetherian X]
    {A B S : ℕ → AddMonoid.End (Group X)} (ha : AreInverseChernSegre A S)
    (hb : AreInverseChernSegre B S) : A = B := by
  have h₀ : S 0 = 1 := by simpa [ha.1] using ha.2 0
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := (ha.2 k).trans (hb.2 k).symm
    have hs : (∑ i ∈ Finset.range k, A i * S (k - i)) =
        ∑ i ∈ Finset.range k, B i * S (k - i) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    simp only [Finset.sum_range_succ, Nat.sub_self, h₀, mul_one, hs, add_right_inj] at he
    exact he

/-- The Chern family specified by the geometric Segre construction is unique. -/
theorem IsChernFamily.unique {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    {s : X ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType s] {E : X.Modules} {r : ℕ}
    {C D : ℕ → AddMonoid.End (Group X)} (hC : IsChernFamily s E r C)
    (hD : IsChernFamily s E r D) : C = D := by
  obtain ⟨A, hA, ha⟩ := hC
  obtain ⟨B, hB, hb⟩ := hD
  obtain rfl : A = B := funext fun j => (hA j).unique (hB j)
  exact ha.unique_left hb

end TasepSchubert.Chow
