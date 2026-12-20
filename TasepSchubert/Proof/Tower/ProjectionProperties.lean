/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Bridge.ProjectivePullback
public import TasepSchubert.Proof.Chow.TowerOperators
public import TasepSchubert.Proof.Chow.IsoPush

/-!
# The projection of a projective tower

Smoothness and properness at each line choice give the same properties for the composite.
Composing the integral-preimage operators yields pullback by the entire projection, not
just the pullbacks for the individual factors.
-/

public section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Bridge
open CategoryTheory.Limits
open Stacks.Chow (fieldChowSituation)

universe u

/-- A tower over a Noetherian scheme remains Noetherian, including the empty tower. -/
theorem isNoetherian_of_proper {X S : Scheme.{u}} [IsNoetherian S] (p : X ⟶ S)
    [IsProper p] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  exact ⟨⟩

/-- An iterated positive-rank line-choice tower is proper and smooth. -/
theorem projectiveTower_proper_smooth {X S : Scheme.{u}} {p : X ⟶ S} {f : List ℕ}
    (h : IsProjectiveTower p f) : IsProper p ∧ Smooth p := by
  induction h with
  | nil p _ => exact ⟨inferInstance, inferInstance⟩
  | step p E L i hr hp _ ih =>
    obtain ⟨_, _, _, _⟩ := projectiveTower_of_lines hp _ hr
    obtain ⟨_, _⟩ := ih
    exact ⟨inferInstance, inferInstance⟩

/-- An isomorphism's integral inverse-image operator is push along the inverse isomorphism. -/
theorem integralPreimagePullback_iso {X S : Scheme.{u}} [IsNoetherian X] [IsNoetherian S]
    (e : X ≅ S) : IsIntegralPreimagePullback e.hom (pushIso e.symm) := by
  intro Z i _ _
  let t := asIso (pullback.snd e.hom i)
  have := IsIntegral.of_isIso t.inv
  refine ⟨inferInstance, (pushIso_subvarietyClass e.symm i).trans ?_⟩
  symm
  apply subvarietyClass_of_iso _ _ t
  rw [← Category.assoc]
  change (pullback.snd e.hom i ≫ i) ≫ e.inv = _
  rw [← pullback.condition, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The whole projection has a pullback sending integral classes to integral preimages. -/
theorem projectiveTower_integralPull {K : Type u} [Field K] {S X : Scheme.{u}} [IsNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] {p : X ⟶ S} {f : List ℕ}
    (h : IsProjectiveTower p f) :
    haveI := (projectiveTower_proper_smooth h).1
    haveI := isNoetherian_of_proper p
    ∃ pull, IsIntegralPreimagePullback p pull := by
  induction h with
  | nil p _ =>
    have := isNoetherian_of_proper p
    exact ⟨_, integralPreimagePullback_iso (asIso p)⟩
  | @step Y Z q dims d p E L i hr hp hq ih =>
    have := (projectiveTower_proper_smooth hq).1
    have := isNoetherian_of_proper q
    obtain ⟨_, _, hd, ht⟩ := projectiveTower_of_lines hp _ hr
    have := isNoetherian_of_proper p
    obtain ⟨u, hu⟩ := ih
    let C := fieldChowSituation K
    let t : Z ⟶ C.S := q ≫ s
    have : LocallyOfFiniteType t := inferInstanceAs (LocallyOfFiniteType (q ≫ s))
    exact ⟨_, (isIntegralPreimagePullback_pullTotal C t p d hd ht).comp hu⟩

end TasepSchubert.Tower
