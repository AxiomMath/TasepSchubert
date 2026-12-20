/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.LocallyFinsupp.Pushforward
import TasepSchubert.Proof.Chow.IntegralPreimages
import TasepSchubert.Proof.Chow.PushComposition

/-!
# Transporting cycles and Chow groups along an isomorphism

A closed immersion extends a cycle by zero without changing its coefficients. For an
isomorphism this reindexes points and carries principal cycles to principal cycles by composing
their closed immersion with the isomorphism; the rational function does not change.
-/

public noncomputable section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory

universe u

/-- Extension by a closed immersion preserves every cycle coefficient on its image. -/
theorem map_closedImmersion_apply {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (D : AlgebraicCycle X ℤ) (x : X) : D.map i Order.height Order.height (i x) = D x := by
  have h : i ⁻¹' {i x} = {x} := by
    ext z
    exact i.isClosedEmbedding.injective.eq_iff
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, h, finsum_mem_singleton]
  simp [AlgebraicCycle.mapCoeff, height_image_closedImmersion, residueDegree_closedImmersion]

/-- The cycle map of an isomorphism as an additive map. -/
private def cycleMapIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    AlgebraicCycle X ℤ →+ AlgebraicCycle Y ℤ where
  toFun := AlgebraicCycle.map e.hom Order.height Order.height
  map_zero' := by
    ext y
    obtain ⟨x, rfl⟩ := e.hom.surjective y
    exact map_closedImmersion_apply e.hom 0 x
  map_add' A B := by
    ext y
    obtain ⟨x, rfl⟩ := e.hom.surjective y
    change (A + B).map e.hom _ _ (e.hom x) = A.map e.hom _ _ (e.hom x) + B.map e.hom _ _ _
    simp only [map_closedImmersion_apply]
    rfl

/-- The same rational function on the same integral source represents the transported
principal cycle; only its immersion in the ambient scheme changes. -/
private theorem principal_map_iso {X Y : Scheme.{u}} (e : X ≅ Y) {D : AlgebraicCycle X ℤ}
    (hD : IsPrincipalCycle D) : IsPrincipalCycle (cycleMapIso e D) := by
  obtain ⟨Z, i, hi, hZ, hnoeth, a, ha, h₁, h₂⟩ := hD
  refine ⟨Z, i ≫ e.hom, inferInstance, hZ, hnoeth, a, ha, fun z => ?_, fun y hy => ?_⟩
  · exact (map_closedImmersion_apply e.hom D (i z)).trans (h₁ z)
  · obtain ⟨x, rfl⟩ := e.hom.surjective y
    exact (map_closedImmersion_apply e.hom D x).trans (h₂ x fun ⟨z, hz⟩ =>
      hy ⟨z, congrArg e.hom hz⟩)

/-- An isomorphism induces the proper push on Chow groups by descent through principal cycles. -/
def pushIso {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (e : X ≅ Y) :
    Group X →+ Group Y :=
  QuotientAddGroup.map _ _ (cycleMapIso e) (by
    apply (AddSubgroup.closure_le _).mpr
    intro D hD
    exact AddSubgroup.subset_closure (principal_map_iso e hD))

/-- The operator induced by an isomorphism uses the genuine cycle pushforward. -/
theorem isProperPushforwardOperator_iso {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    (e : X ≅ Y) : IsProperPushforwardOperator s e.hom (pushIso e) := fun _ => rfl

/-- Pushforward by an isomorphism carries an integral closed generator to its composite
immersion with the same coefficient. -/
theorem pushIso_subvarietyClass {X Y Z : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [IsIntegral Z] (e : X ≅ Y) (i : Z ⟶ X) [IsClosedImmersion i] :
    pushIso e (subvarietyClass i) = subvarietyClass (i ≫ e.hom) := by
  classical
  change cycleClass (AlgebraicCycle.map e.hom _ _ _) = cycleClass _
  rw [map_single_closedImmersion]
  rfl

/-- Pushing an already-pushed cycle along an isomorphism gives the push along the
composite. No descent theorem for the first morphism is needed. -/
theorem pushIso_cycleClass_map {X Y Z : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [CompactSpace Z] (e : X ≅ Y) (i : Z ⟶ X) [IsClosedImmersion i] (D : AlgebraicCycle Z ℤ) :
    pushIso e (cycleClass (D.map i Order.height Order.height)) =
      cycleClass (D.map (i ≫ e.hom) Order.height Order.height) := by
  classical
  rw [map_cycle_eq_sum i D, map_sum, map_sum, map_cycle_eq_sum (i ≫ e.hom) D, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change cycleClass (AlgebraicCycle.map e.hom _ _ _) = _
  rw [map_single_closedImmersion]
  simp [AlgebraicCycle.mapCoeff, height_image_closedImmersion, residueDegree_closedImmersion]

end TasepSchubert.Chow
