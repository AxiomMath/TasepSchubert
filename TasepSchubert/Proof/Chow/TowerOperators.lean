/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import TasepSchubert.Attr
import TasepSchubert.Proof.Chow.Generators
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Push and pull along a tower

The cycle-level predicates specifying push and pull determine the operators uniquely. The
identity projection acts as the identity, and composing integral-preimage pullbacks amounts
to pasting the two squares defining a preimage.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- Replacing an integral closed subvariety by an isomorphic presentation leaves its
unit-multiplicity class unchanged. -/
theorem subvarietyClass_of_iso {X Z W : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    [IsIntegral W] (i : Z ⟶ X) (j : W ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (e : Z ≅ W) (he : e.hom ≫ j = i) : subvarietyClass i = subvarietyClass j := by
  have hpoint := congrArg (fun f : Z ⟶ X => f (genericPoint Z)) he
  change j (e.hom (genericPoint Z)) = i (genericPoint Z) at hpoint
  rw [genericPoint_eq_of_isOpenImmersion] at hpoint
  simp only [subvarietyClass, hpoint]

/-- A cycle-level proper pushforward formula determines at most one operator. -/
theorem IsProperPushforwardOperator.unique {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] {s : Y ⟶ Spec (CommRingCat.of K)}
    [LocallyOfFiniteType s] {p : X ⟶ Y} [IsProper p] {f g : Group X →+ Group Y}
    (hf : IsProperPushforwardOperator s p f) (hg : IsProperPushforwardOperator s p g) : f = g := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective (rationalEquivalences X) a
  exact (hf D).trans (hg D).symm

/-- The identity morphism pushes cycles to themselves. -/
theorem isProperPushforwardOperator_id {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] :
    IsProperPushforwardOperator s (𝟙 X) (AddMonoidHom.id (Group X)) := by
  intro D
  simp

/-- The pullback predicate on integral generators determines the entire additive operator. -/
theorem IsIntegralPreimagePullback.unique {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    {p : X ⟶ Y} {f g : Group Y →+ Group X} (hf : IsIntegralPreimagePullback p f)
    (hg : IsIntegralPreimagePullback p g) : f = g := by
  apply hom_ext_subvarieties
  intro Z i hZ hi
  obtain ⟨_, hfi⟩ := hf Z i
  obtain ⟨_, hgi⟩ := hg Z i
  exact hfi.trans hgi.symm

/-- For the empty tower, the preimage of each integral generator is the generator itself. -/
theorem isIntegralPreimagePullback_id (X : Scheme.{u}) [IsNoetherian X] :
    IsIntegralPreimagePullback (𝟙 X) (AddMonoidHom.id (Group X)) := by
  intro Z i hZ hi
  let e := asIso (pullback.snd (𝟙 X) i)
  let := IsIntegral.of_isIso e.inv
  refine ⟨inferInstance, ?_⟩
  exact (subvarietyClass_of_iso _ i e (by
    simpa [e] using (pullback.condition (f := 𝟙 X) (g := i)).symm)).symm

/-- In a composite tower the two scheme-theoretic inverse images are the inverse image along
its composite, with multiplicity one. -/
@[tasep_schubert "lem_geometry_comp_pull"]
theorem IsIntegralPreimagePullback.comp {X Y S : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] [IsNoetherian S] {p : X ⟶ Y} {q : Y ⟶ S}
    {f : Group S →+ Group Y} {g : Group Y →+ Group X}
    (hg : IsIntegralPreimagePullback p g) (hf : IsIntegralPreimagePullback q f) :
    IsIntegralPreimagePullback (p ≫ q) (g.comp f) := by
  intro Z i hZ hi
  obtain ⟨h₁, hfi⟩ := hf Z i
  obtain ⟨h₂, hgi⟩ := hg (pullback q i) (pullback.fst q i)
  let e := pullbackRightPullbackFstIso q i p
  let := IsIntegral.of_isIso e.hom
  refine ⟨inferInstance, ?_⟩
  rw [AddMonoidHom.comp_apply, hfi, hgi]
  exact subvarietyClass_of_iso _ _ e (by simp [e])

end TasepSchubert.Chow
