/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.DominantPrimeCycle
public import TasepSchubert.Bridge.FirstChern
public import TasepSchubert.Bridge.Height

/-!
# The first Chern operator of an invertible module

The Stacks first Chern class of an invertible module, assembled on total Chow groups, is the
unique first Chern operator.

## Main definitions

* `firstChernTotal`: The Stacks first Chern class of an invertible module on total Chow groups.

## Main results

* `isFirstChernOperator_firstChernTotal`: The Stacks first Chern class is a first Chern operator.
* `eq_firstChernTotal`: A first Chern operator is the Stacks first Chern class.
* `isFirstChernOperator_iff`: An endomorphism is a first Chern operator if and only if it is the
  Stacks first Chern class.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (ChowSituation chowGroup fieldChowSituation chowGroupCast firstChernClassCapChow
  firstChernClassCapOfInvertible weilDivisorAlgebraicCycle)
open Stacks.Divisors (weilDivisorOfMeromorphicSection)
open scoped DirectSum

universe u

/-- Additive maps out of the total Chow group agreeing on subvariety classes are equal. -/
theorem addMonoidHom_ext_subvarietyClass {X : Scheme.{u}} [IsNoetherian X] {M : Type*}
    [AddCommGroup M] {T T' : Chow.Group X →+ M}
    (h : ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsIntegral Z] [IsClosedImmersion i],
      T (Chow.subvarietyClass i) = T' (Chow.subvarietyClass i)) : T = T' := by
  classical
  have hsingle (x : X) : T (Chow.cycleClass (Function.locallyFinsuppWithin.single x 1)) =
      T' (Chow.cycleClass (Function.locallyFinsuppWithin.single x 1)) := by
    let W := Stacks.Chow.integralComponentAt x
    have : IsIntegral W.subscheme := Stacks.Chow.isIntegral_integralComponentAt x
    have hx : W.subschemeι (genericPoint W.subscheme) = x :=
      Stacks.Chow.genericPointOf_integralComponentAt x
    have hW : Chow.subvarietyClass W.subschemeι =
        Chow.cycleClass (Function.locallyFinsuppWithin.single x 1) := by
      rw [Chow.subvarietyClass, hx]
    rw [← hW]
    exact h _ _
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  let t := D.finite_support.toFinset
  have hdecomp : D = ∑ x ∈ t, D x •
      (Function.locallyFinsuppWithin.single x 1 : AlgebraicCycle X ℤ) := calc
    D = ∑ x ∈ t, Function.locallyFinsuppWithin.single x (D x) :=
      (Function.locallyFinsuppWithin.sum_apply_smul_single_eq_self_on_univ D.finite_support).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
      apply Function.locallyFinsuppWithin.ext
      intro y
      change (Function.locallyFinsuppWithin.single x (D x) : AlgebraicCycle X ℤ) y =
        (↑(D x • Function.locallyFinsuppWithin.single x (1 : ℤ)) : X → ℤ) y
      by_cases h : y = x <;>
        simp [Function.locallyFinsuppWithin.coe_zsmul,
          Function.locallyFinsuppWithin.single_apply, h]
  have key (R : Chow.Group X →+ M) : R (Chow.cycleClass D) = ∑ x ∈ t, D x •
      R (Chow.cycleClass (Function.locallyFinsuppWithin.single x 1)) := by
    refine (congrArg (fun E => R (Chow.cycleClass E)) hdecomp).trans ?_
    simp only [map_sum, map_zsmul]
  exact (key T).trans ((Finset.sum_congr rfl fun x _ => by rw [hsingle x]).trans (key T').symm)

section Total

variable (C : ChowSituation.{u}) {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S)
  [LocallyOfFiniteType s] (L : X.Modules) [Invertible L]

/-- The Stacks first Chern class of an invertible module on total Chow groups. -/
noncomputable def firstChernTotal : AddMonoid.End (Chow.Group X) :=
  (DirectSum.toAddMonoid fun k : ℤ => (ofChowGroup C s (k - 1)).comp
    ((firstChernClassCapChow C (k - 1) s L).comp
      (chowGroupCast C s (sub_add_cancel k 1).symm).toAddMonoidHom)).comp
    (directSumChowGroupEquiv C s).symm.toAddMonoidHom

/-- Capping with the first Chern class and including into the total Chow group is unchanged by
transporting a class along an equality of degrees `m + 1 = j + 1` with `j = m`. -/
theorem firstChernTotal_aux {m j : ℤ} (hj : j = m) (h : m + 1 = j + 1)
    (a : chowGroup C s (m + 1)) :
    ofChowGroup C s j (firstChernClassCapChow C j s L (chowGroupCast C s h a)) =
      ofChowGroup C s m (firstChernClassCapChow C m s L a) := by
  subst hj
  rfl

/-- On the image of `chowGroup C s (m + 1)`, `firstChernTotal` is the first Chern class cap
`chowGroup C s (m + 1) → chowGroup C s m` followed by inclusion into the total Chow group. -/
theorem firstChernTotal_ofChowGroup (m : ℤ) (a : chowGroup C s (m + 1)) :
    firstChernTotal C s L (ofChowGroup C s (m + 1) a) =
      ofChowGroup C s m (firstChernClassCapChow C m s L a) := by
  classical
  have h : (directSumChowGroupEquiv C s).symm (ofChowGroup C s (m + 1) a) =
      DirectSum.of (fun k => chowGroup C s k) (m + 1) a := by
    rw [AddEquiv.symm_apply_eq]
    exact (DirectSum.toAddMonoid_of _ _ _).symm
  change DirectSum.toAddMonoid _ ((directSumChowGroupEquiv C s).symm _) = _
  rw [h, DirectSum.toAddMonoid_of]
  exact firstChernTotal_aux C s L (add_sub_cancel_right m 1) _ a

end Total

section Field

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsNoetherian X]
  (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s] (L : X.Modules) [Invertible L]

/-- On an integral closed subscheme the Stacks first Chern class is the class of the divisor of
any nonzero meromorphic section of the restriction. -/
theorem firstChernTotal_subvarietyClass {Z : Scheme.{u}} (i : Z ⟶ X) [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsClosedImmersion i] [Invertible ((Scheme.Modules.pullback i).obj L)]
    {t : ((Scheme.Modules.pullback i).obj L).presheaf.stalk (genericPoint Z)} (ht : t ≠ 0) :
    firstChernTotal (fieldChowSituation K) s L (Chow.subvarietyClass i) =
      Chow.cycleClass ((weilDivisorAlgebraicCycle (weilDivisorOfMeromorphicSection
        (isTrivializedNear ((Scheme.Modules.pullback i).obj L)) t)).map i
          Order.height Order.height) := by
  let C := fieldChowSituation K
  let n : ℤ := Stacks.Chow.relativeDimension C.dimensionFunction s (i (genericPoint Z))
  have hZ : Stacks.Chow.schemeDeltaDimension C (i ≫ s) = (n : EInt) := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint,
      Stacks.Chow.relativeDimension_comp_closedImmersion]
  have hsub : Chow.subvarietyClass i = ofChowGroup C s (n - 1 + 1)
      (QuotientAddGroup.mk' _
        (Stacks.Chow.cycleAssociatedToClosedSubscheme C s i (n - 1 + 1))) := by
    rw [ofChowGroup_mk, Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C s i (n - 1 + 1)
      (sub_add_cancel n 1).symm, Chow.subvarietyClass]
  have h1 := Stacks.Chow.properChowPushforward_firstChernClassCapOfInvertible C (i ≫ s) s i rfl
    (n - 1) L (Stacks.Chow.cycleAssociatedToClosedSubscheme C (i ≫ s) (𝟙 Z) (n - 1 + 1))
  rw [Stacks.Chow.properPushforward_cycleAssociatedToClosedSubscheme_id] at h1
  have h2 := Stacks.Chow.firstChernClassCapOfInvertible_fundamentalCycle_eq_mk C (i ≫ s) hZ
    ((Scheme.Modules.pullback i).obj L) t ht
  rw [hsub, firstChernTotal_ofChowGroup]
  refine (congrArg (ofChowGroup C s (n - 1)) (h1.symm.trans (congrArg _ h2))).trans ?_
  rw [map_height_eq_map_relativeDimension K (i ≫ s) s i]
  rfl

/-- The Stacks first Chern class is a first Chern operator. -/
theorem isFirstChernOperator_firstChernTotal (hL : Chow.HasRank L 1) :
    Chow.IsFirstChernOperator L (firstChernTotal (fieldChowSituation K) s L) := by
  refine ⟨hL, fun Z i _ _ _ => ?_⟩
  have : Invertible ((Scheme.Modules.pullback i).obj L) :=
    Stacks.Chow.isInvertible_presheaf_modulePullback L i
  obtain ⟨t, ht⟩ := Stacks.Divisors.exists_ne_zero_genericStalk
    (isTrivializedNear ((Scheme.Modules.pullback i).obj L) (genericPoint Z))
  exact ⟨_, isRationalSectionDivisor_weilDivisor _ ht,
    firstChernTotal_subvarietyClass K s L i ht⟩

/-- A first Chern operator is the Stacks first Chern class. -/
theorem eq_firstChernTotal {c : AddMonoid.End (Chow.Group X)}
    (hc : Chow.IsFirstChernOperator L c) : c = firstChernTotal (fieldChowSituation K) s L := by
  refine addMonoidHom_ext_subvarietyClass fun Z i _ _ => ?_
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : Invertible ((Scheme.Modules.pullback i).obj L) :=
    Stacks.Chow.isInvertible_presheaf_modulePullback L i
  obtain ⟨D, hD, hcD⟩ := hc.2 Z i
  obtain ⟨t, ht, rfl⟩ := exists_eq_weilDivisor _ hD
  exact hcD.trans (firstChernTotal_subvarietyClass K s L i ht).symm

/-- For an invertible module of rank one, an endomorphism of the total Chow group is a first
Chern operator if and only if it is the Stacks first Chern class. -/
theorem isFirstChernOperator_iff (hL : Chow.HasRank L 1) (c : AddMonoid.End (Chow.Group X)) :
    Chow.IsFirstChernOperator L c ↔ c = firstChernTotal (fieldChowSituation K) s L :=
  ⟨eq_firstChernTotal K s L, fun h => h ▸ isFirstChernOperator_firstChernTotal K s L hL⟩

end Field

end TasepSchubert.Bridge
