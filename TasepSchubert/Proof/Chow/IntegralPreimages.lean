/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.EquivariantInputs
import TasepSchubert.Attr
import TasepSchubert.Proof.Chow.PushComposition
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Topology.Sober

/-!
# Integral preimages as flat pullbacks

The generically reduced preimage of an integral generator has generic multiplicity one.
In a tower the preimage itself is integral. This identifies the pullback supplied by the
projective bundle formula with the flat pullback used in the Chern identities.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Function.locallyFinsuppWithin Limits

universe u

/-- A closed immersion preserves the dimension of the closure of each point. -/
theorem height_image_closedImmersion {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (x : X) : Order.height (i x) = Order.height x := by
  refine le_antisymm (height_image_le_of_closed i i.isClosedMap x) ?_
  apply Order.height_le_height_apply_of_strictMono
  intro a b hab
  refine lt_of_le_not_ge (i.base.hom.map_specializes hab.le) fun h => hab.not_ge ?_
  exact i.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp h

/-- On a closed immersion the map of residue fields is bijective, hence has degree one. -/
theorem residueDegree_closedImmersion {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (x : X) : i.residueDegree x = 1 := by
  let := (i.residueFieldMap x).hom.toAlgebra
  apply Module.finrank_of_bijective_algebraMap
  change Function.Bijective (i.residueFieldMap x).hom
  refine ⟨(i.residueFieldMap x).hom.injective, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := X.presheaf.stalk x) z
  obtain ⟨b, rfl⟩ := i.stalkMap_surjective x a
  exact ⟨Y.residue (i x) b, DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap i x)) b⟩

/-- A closed immersion extends a point cycle with the same coefficient. -/
theorem map_single_closedImmersion {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    [DecidableEq X] [DecidableEq Y] (x : X) (a : ℤ) :
    AlgebraicCycle.map i Order.height Order.height (single x a) = single (i x) a := by
  rw [map_single_cycle]
  simp [AlgebraicCycle.mapCoeff, height_image_closedImmersion, residueDegree_closedImmersion]

/-- The fundamental cycle of an integral scheme is one copy of its generic point. -/
theorem isFundamentalCycle_integral (Z : Scheme.{u}) [IsIntegral Z] [DecidableEq Z] :
    IsFundamentalCycle (single (genericPoint Z) 1 : AlgebraicCycle Z ℤ) := by
  intro x
  rw [genericPoints_eq_singleton]
  constructor
  · rintro rfl
    refine ⟨1, ?_, by simp⟩
    change Module.length Z.functionField Z.functionField = 1
    exact Module.length_eq_one _ _
  · intro hx
    change x ≠ genericPoint Z at hx
    simp [single_apply, hx]

/-- For a flat map with integral scheme-theoretic preimages, the two pullback predicates
agree on the direction needed to apply Fulton's flat compatibility of Chern classes. -/
@[tasep_schubert "lem_geometry_integral_flat_pull"]
theorem IsIntegralPreimagePullback.isFlatPullbackOperator {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] {p : X ⟶ Y} [Flat p] {pull : Group Y →+ Group X}
    (hp : IsIntegralPreimagePullback p pull) : IsFlatPullbackOperator p pull := by
  classical
  refine ⟨inferInstance, fun Z i _ _ => ?_⟩
  obtain ⟨hZ, hi⟩ := hp Z i
  refine ⟨_, isFundamentalCycle_integral _, ?_⟩
  rw [map_single_closedImmersion]
  exact hi

end TasepSchubert.Chow
