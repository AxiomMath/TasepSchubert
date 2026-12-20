/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.FirstChernClassCanonical
public import TasepSchubert.Bridge.FirstChernOperator
public import TasepSchubert.Bridge.VectorBundlePullback

/-!
# Proper pushforward on total Chow groups

To assemble the degreewise pushforwards, group the cycles by dimension. A point can contribute
only to a point of the same dimension, so pushing forward commutes with taking a component.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (ChowSituation chowGroup properChowPushforward properPushforward
  properPushforwardFactorsThroughRationalEquivalence_of_isProper fieldChowSituation)
open scoped DirectSum

universe u

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
  (s : Y ⟶ C.S) [LocallyOfFiniteType s] (f : X ⟶ Y) [IsProper f]

/-- Proper pushforward, assembled from the Stacks maps in each dimension. -/
noncomputable def properPushTotal : Chow.Group X →+ Chow.Group Y :=
  (DirectSum.toAddMonoid fun k : ℤ => (ofChowGroup C s k).comp
    (properChowPushforward C (f ≫ s) s f rfl k
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper C (f ≫ s) s f rfl k))).comp
    (directSumChowGroupEquiv C (f ≫ s)).symm.toAddMonoidHom

/-- On a homogeneous class, total proper pushforward is the graded Stacks pushforward. -/
theorem properPushTotal_ofChowGroup (k : ℤ) (a : chowGroup C (f ≫ s) k) :
    properPushTotal C s f (ofChowGroup C (f ≫ s) k a) =
      ofChowGroup C s k (properChowPushforward C (f ≫ s) s f rfl k
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper C (f ≫ s) s f rfl k)
        a) := by
  classical
  have h : (directSumChowGroupEquiv C (f ≫ s)).symm (ofChowGroup C (f ≫ s) k a) =
      DirectSum.of (fun k => chowGroup C (f ≫ s) k) k a := by
    rw [AddEquiv.symm_apply_eq]
    exact (DirectSum.toAddMonoid_of _ _ _).symm
  change DirectSum.toAddMonoid _ ((directSumChowGroupEquiv C (f ≫ s)).symm _) = _
  rw [h, DirectSum.toAddMonoid_of]
  rfl

/-- The dimension component of a pushforward is the pushforward of the component. -/
theorem classComponent_properPushTotal (k : ℤ) (a : Chow.Group X) :
    classComponent C s k (properPushTotal C s f a) =
      properChowPushforward C (f ≫ s) s f rfl k
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper C (f ≫ s) s f rfl k)
        (classComponent C (f ≫ s) k a) := by
  induction a using induction_ofChowGroup C (f ≫ s) with
  | h0 => simp
  | hof l a =>
    rw [properPushTotal_ofChowGroup]
    by_cases h : l = k
    · subst h
      rw [classComponent_ofChowGroup, classComponent_ofChowGroup]
    · rw [classComponent_ofChowGroup_of_ne C s h, classComponent_ofChowGroup_of_ne C _ h, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- Dimension-preserving weights in the cycle pushforward discard all other components. -/
theorem properPushforward_cycleComponent (k : ℤ) (D : AlgebraicCycle X ℤ) :
    properPushforward C (f ≫ s) s f rfl k (cycleComponent C (f ≫ s) k D) =
      cycleComponent C s k (D.map f (Stacks.Chow.relativeDimension C.dimensionFunction (f ≫ s))
        (Stacks.Chow.relativeDimension C.dimensionFunction s)) := by
  classical
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  by_cases hy : Stacks.Chow.relativeDimension C.dimensionFunction s y = k
  · rw [cycleComponent_apply_of_eq C s _ hy, Stacks.Chow.properPushforward_apply]
    simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, AlgebraicCycle.mapCoeff]
    apply finsum_mem_congr rfl
    intro x hx
    have hxy : f.base x = y := hx
    by_cases hxk : Stacks.Chow.relativeDimension C.dimensionFunction (f ≫ s) x = k
    · simp [cycleComponent_apply_of_eq C _ _ hxk, hxy, hy, hxk]
    · simp [hxy, hy, hxk]
  · rw [cycleComponent_apply_of_ne C s _ hy]
    apply not_not.mp
    intro hn
    exact hy ((Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C s k _).mp
      (properPushforward C (f ≫ s) s f rfl k (cycleComponent C (f ≫ s) k D)).property y hn)

/-- The total Stacks pushforward computes the cycle formula with the project's height weights. -/
theorem isProperPushforwardOperator_properPushTotal (K : Type u) [Field K]
    (t : Y ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType t] :
    Chow.IsProperPushforwardOperator t f (properPushTotal (fieldChowSituation K) t f) := by
  intro D
  apply sub_eq_zero.mp
  apply eq_zero_of_classComponent (fieldChowSituation K) t
  intro k
  rw [map_sub, classComponent_properPushTotal, classComponent_cycleClass,
    Stacks.Chow.properChowPushforward_mk, classComponent_cycleClass,
    map_height_eq_map_relativeDimension K (f ≫ t) t f, properPushforward_cycleComponent, sub_self]

/-- Projection formula for the first Chern class on total Chow groups. -/
theorem properPushTotal_firstChernTotal (L : Y.Modules) [Invertible L]
    [Invertible ((Scheme.Modules.pullback f).obj L)] (a : Chow.Group X) :
    properPushTotal C s f (firstChernTotal C (f ≫ s) ((Scheme.Modules.pullback f).obj L) a) =
      firstChernTotal C s L (properPushTotal C s f a) := by
  induction a using induction_ofChowGroup C (f ≫ s) with
  | h0 => simp
  | hof k a =>
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by omega⟩
    rw [firstChernTotal_ofChowGroup, properPushTotal_ofChowGroup, properPushTotal_ofChowGroup,
      firstChernTotal_ofChowGroup,
      Stacks.Chow.properChowPushforward_firstChernClassCapChow_of_isProper C (f ≫ s) s f rfl j L]
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Reading the source degree with any equal structure map does not affect pushforward. -/
theorem properPushTotal_ofChowGroup_over (t : X ⟶ C.S) [LocallyOfFiniteType t]
    (h : f ≫ s = t) (k : ℤ) (a : chowGroup C t k) :
    properPushTotal C s f (ofChowGroup C t k a) =
      ofChowGroup C s k (properChowPushforward C t s f h k
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper C t s f h k) a) := by
  subst h
  exact properPushTotal_ofChowGroup C s f k a

/-- Pushing forward along successive proper maps is pushing forward along their composite. -/
theorem properPushTotal_comp {W : Scheme.{u}} [IsNoetherian W] (g : W ⟶ X) [IsProper g]
    (a : Chow.Group W) :
    properPushTotal C s f (properPushTotal C (f ≫ s) g a) = properPushTotal C s (g ≫ f) a := by
  induction a using induction_ofChowGroup C ((g ≫ f) ≫ s) with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof k a =>
    rw [properPushTotal_ofChowGroup_over C (f ≫ s) g _ (Category.assoc g f s).symm,
      properPushTotal_ofChowGroup, properPushTotal_ofChowGroup]
    exact congrArg _ (DFunLike.congr_fun (Stacks.Chow.properChowPushforward_comp C _ _ _ g f
      (Category.assoc g f s).symm rfl k _
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper C _ _ f rfl k)) a)

/-- The proper pushforward of an integral scheme's fundamental class under a closed immersion
is the corresponding integral closed generator. -/
theorem properPushTotal_subvarietyClass_id [IsClosedImmersion f] [IsIntegral X] :
    properPushTotal C s f (Chow.subvarietyClass (𝟙 X)) = Chow.subvarietyClass f := by
  let k := Stacks.Chow.relativeDimension C.dimensionFunction s (f (genericPoint X))
  have hs : Stacks.Chow.relativeDimension C.dimensionFunction (f ≫ s)
      ((𝟙 X) (genericPoint X)) = k :=
    Stacks.Chow.relativeDimension_comp_closedImmersion C.dimensionFunction f s _
  have h : Chow.subvarietyClass (𝟙 X) = ofChowGroup C (f ≫ s) k
      (QuotientAddGroup.mk' _
        (Stacks.Chow.cycleAssociatedToClosedSubscheme C (f ≫ s) (𝟙 X) k)) := by
    rw [ofChowGroup_mk, Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single _ _ _ _ hs,
      Chow.subvarietyClass]
  rw [h, properPushTotal_ofChowGroup, Stacks.Chow.properChowPushforward_mk,
    Stacks.Chow.properPushforward_cycleAssociatedToClosedSubscheme_id, ofChowGroup_mk,
    Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C s f k rfl]
  rfl

end TasepSchubert.Bridge
