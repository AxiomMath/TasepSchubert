/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Bridge.VectorBundlePullback
import TasepSchubert.Proof.Chow.Generators
import TasepSchubert.Proof.Chow.IsoPush
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.StalkLengthGenericPoint
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.Cycles
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components

/-!
# Comparing flat pullbacks on Chow groups

An integral closed generator pulls back to the fundamental cycle of its scheme-theoretic
preimage, with its generic lengths. All components of this preimage occur in the one degree
specified by flatness and the common dimension of the fibres.
-/

public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Chow (fieldChowSituation cycleAssociatedToClosedSubscheme)

universe u

/-- The generic-point height test on the fibres gives their common relative dimension. -/
theorem relativeDimension_of_genericHeights {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (d : ℕ)
    (hd : ∀ (y : Y) (z : f.fiber y), z ∈ genericPoints (f.fiber y) → Order.height z = d) :
    AlgebraicGeometry.RelativeDimension f d := by
  apply (relativeDimension_iff_forall_topologicalKrullDimAt f d).2
  intro x
  have := Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField f (f x)
  obtain ⟨W, hW, -, hw⟩ :=
    exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt
      (Y.residueField (f x)) _ (f.fiberToSpecResidueField (f x)) (f.asFiber x)
  let z := genericPoints.ofComponent ⟨W, hW⟩
  have hz : closure ({z.val} : Set (f.fiber (f x))) = W :=
    genericPoints.isGenericPoint_ofComponent ⟨W, hW⟩
  rw [← hw, ← hz, topologicalKrullDim_closure_singleton_eq_height, hd _ _ z.property]
  rfl

/-- On a pure-dimensional closed subscheme, Stacks' associated cycle is the push of the
fundamental cycle in the total-cycle presentation, including nonreduced multiplicities. -/
theorem map_fundamentalCycle_eq_associated {C : Stacks.Chow.ChowSituation.{u}} {X Z : Scheme.{u}}
    (s : X ⟶ C.S) [LocallyOfFiniteType s] (i : Z ⟶ X) [IsClosedImmersion i] (k : ℤ)
    (hk : ∀ z : genericPoints Z,
      Stacks.Chow.relativeDimension C.dimensionFunction s (i z.val) = k)
    (D : AlgebraicCycle Z ℤ) (hD : IsFundamentalCycle D) :
    D.map i Order.height Order.height = (cycleAssociatedToClosedSubscheme C s i k).val := by
  classical
  apply Function.locallyFinsuppWithin.ext
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    rw [Chow.map_closedImmersion_apply]
    by_cases hz : z ∈ genericPoints Z
    · obtain ⟨n, hn, hn'⟩ := (hD z).1 hz
      rw [Stacks.Chow.cycleAssociatedToClosedSubscheme_apply C s i k ⟨z, hz⟩ (hk ⟨z, hz⟩),
        Stacks.Chow.componentMultiplicity_eq_length_stalk, hn, hn', ENat.toNat_natCast]
    · rw [(hD z).2 hz]
      exact (Stacks.Chow.cycleAssociatedToClosedSubscheme_apply_eq_zero C s i k _
        fun ⟨y, hy, _⟩ => hz (i.isClosedEmbedding.injective hy ▸ y.property)).symm
  · rw [map_apply_of_notMem_range i _ _ _ _ hx]
    exact (Stacks.Chow.cycleAssociatedToClosedSubscheme_apply_eq_zero C s i k _
      fun ⟨y, hy, _⟩ => hx ⟨_, hy⟩).symm

/-- If all components have degree `k`, the Stacks cycle of the whole scheme in that degree
has the project's fundamental-cycle multiplicities. This also holds for the empty scheme. -/
theorem isFundamentalCycle_associated_id {C : Stacks.Chow.ChowSituation.{u}} {X : Scheme.{u}}
    (s : X ⟶ C.S) [LocallyOfFiniteType s] (k : ℤ)
    (hk : ∀ x : genericPoints X, Stacks.Chow.relativeDimension C.dimensionFunction s x.val = k) :
    IsFundamentalCycle (cycleAssociatedToClosedSubscheme C s (𝟙 X) k).val := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  intro x
  constructor
  · intro hx
    have h := (Stacks.Chow.length_stalk_ne_top_iff_mem_genericPoints x).2 hx
    refine ⟨_, (ENat.natCast_toNat h).symm, ?_⟩
    exact (Stacks.Chow.cycleAssociatedToClosedSubscheme_apply C s (𝟙 X) k ⟨x, hx⟩
      (hk ⟨x, hx⟩)).trans (Stacks.Chow.componentMultiplicity_eq_length_stalk _ _)
  · intro hx
    apply Stacks.Chow.cycleAssociatedToClosedSubscheme_apply_eq_zero
    rintro ⟨z, hz, _⟩
    exact hx ((show z.val = x from hz) ▸ z.property)

variable (K : Type u) [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : Y ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f] (d : ℕ)
    (hd : AlgebraicGeometry.RelativeDimension f d)

/-- Stacks' flat pull on homogeneous summands satisfies the fundamental-cycle specification
on the total Chow group, including when a preimage is reducible or nonreduced. -/
theorem isFlatPullbackOperator_of_relativeDimension :
    Chow.IsFlatPullbackOperator f (totalMap (fieldChowSituation K) s (f ≫ s) d
      (Stacks.Chow.flatPullbackChowOfRelativeDimension _ (f ≫ s) s f rfl d hd)) := by
  classical
  let C := fieldChowSituation K
  refine ⟨inferInstance, fun Z i _ _ => ?_⟩
  let k := Stacks.Chow.relativeDimension C.dimensionFunction s (i (genericPoint Z))
  have hZ : Stacks.Chow.schemeDeltaDimension C (i ≫ s) = (k : EInt) := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint,
      Stacks.Chow.relativeDimension_comp_closedImmersion]
  have hsub : Chow.subvarietyClass i = ofChowGroup C s k
      (QuotientAddGroup.mk' _ (cycleAssociatedToClosedSubscheme C s i k)) := by
    rw [ofChowGroup_mk, Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C s i k rfl,
      Chow.subvarietyClass]
  let t := pullback.fst f i ≫ f ≫ s
  have hpure (z : genericPoints (pullback f i : Scheme)) :
      Stacks.Chow.relativeDimension C.dimensionFunction t z.val = k + d := by
    let W := genericPoints.component z
    have hw : W.property.1.genericPoint = z.val :=
      ((genericPoints.isGenericPoint z).eq (genericPoints.isGenericPoint_ofComponent W)).symm
    rw [← hw]
    apply Stacks.Chow.relativeDimension_genericPoint_irreducibleComponent C t (i ≫ s)
      (pullback.snd f i) _ d (AlgebraicGeometry.RelativeDimension.of_isPullback
        (IsPullback.of_hasPullback f i) hd) hZ W
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  let D := (cycleAssociatedToClosedSubscheme C t (𝟙 _) (k + d)).val
  have hD : IsFundamentalCycle D := isFundamentalCycle_associated_id t _ hpure
  refine ⟨D, hD, ?_⟩
  rw [hsub, totalMap_ofChowGroup, Stacks.Chow.flatPullbackChowOfRelativeDimension_mk,
    ofChowGroup_mk,
    Stacks.Chow.flatPullback_cycleAssociatedToClosedSubscheme _ _ _ f rfl d hd k i hZ]
  apply congrArg Chow.cycleClass
  symm
  apply map_fundamentalCycle_eq_associated _ _ _ _ D hD
  intro z
  rw [← Stacks.Chow.relativeDimension_comp_closedImmersion]
  exact hpure z

/-- Any total flat pullback with the prescribed generator values is Stacks' graded pullback. -/
theorem flatPullbackOperator_eq_totalMap (pull : Chow.Group Y →+ Chow.Group X)
    (hp : Chow.IsFlatPullbackOperator f pull) :
    pull = totalMap (fieldChowSituation K) s (f ≫ s) d
      (Stacks.Chow.flatPullbackChowOfRelativeDimension _ (f ≫ s) s f rfl d hd) := by
  apply Chow.hom_ext_subvarieties
  intro Z i _ _
  obtain ⟨D, hD, heq⟩ := hp.2 Z i
  obtain ⟨D', hD', heq'⟩ := (isFlatPullbackOperator_of_relativeDimension K s f d hd).2 Z i
  have h : D = D' := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    by_cases hx : x ∈ genericPoints (pullback f i : Scheme)
    · obtain ⟨n, hn, ha⟩ := (hD x).1 hx
      obtain ⟨m, hm, hb⟩ := (hD' x).1 hx
      rw [ha, hb, ENat.natCast_inj.mp (hn.symm.trans hm)]
    · exact ((hD x).2 hx).trans ((hD' x).2 hx).symm
  rw [heq, heq', h]

end TasepSchubert.Bridge
