/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineBundleDeltaDimension
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineBundleReduced
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.BaseChange
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.VectorBundleChowBijective
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleClassConstruction
public import StacksFrontier.AlgebraicGeometry.Chow.DominantPrimeCycle
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.Cycles
public import TasepSchubert.Bridge.RationalEquivalence
public import TasepSchubert.Bridge.VectorBundle

/-!
# Flat pullback to a vector bundle

The Stacks isomorphism on each Chow group assembles to an isomorphism on total Chow groups.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.Chow (ChowSituation chowGroup IsAffineSpaceBundle fieldChowSituation)
open scoped DirectSum

universe u

section Total

variable (C : ChowSituation.{u}) {X V : Scheme.{u}} [IsNoetherian X] [IsNoetherian V]
  (s : X ⟶ C.S) [LocallyOfFiniteType s] (t : V ⟶ C.S) [LocallyOfFiniteType t] (r : ℕ)
  (φ : ∀ k : ℤ, chowGroup C s k →+ chowGroup C t (k + (r : ℤ)))

/-- Maps of Chow groups shifting dimension by `r`, assembled on total Chow groups. -/
noncomputable def totalMap : Chow.Group X →+ Chow.Group V :=
  (DirectSum.toAddMonoid fun k => (ofChowGroup C t (k + (r : ℤ))).comp (φ k)).comp
    (directSumChowGroupEquiv C s).symm.toAddMonoidHom

/-- `totalMap` sends the image of a class `a` of dimension `k` to the image of `φ k a`. -/
theorem totalMap_ofChowGroup (k : ℤ) (a : chowGroup C s k) :
    totalMap C s t r φ (ofChowGroup C s k a) = ofChowGroup C t (k + (r : ℤ)) (φ k a) := by
  classical
  have h : (directSumChowGroupEquiv C s).symm (ofChowGroup C s k a) =
      DirectSum.of (fun k => chowGroup C s k) k a := by
    rw [AddEquiv.symm_apply_eq]
    exact (DirectSum.toAddMonoid_of (ofChowGroup C s) k a).symm
  change DirectSum.toAddMonoid _ ((directSumChowGroupEquiv C s).symm _) = _
  rw [h, DirectSum.toAddMonoid_of]
  rfl

/-- Induction principle on the total Chow group: a property holding for `0` and for the images
of all graded Chow groups, and closed under addition, holds for every class. -/
theorem induction_ofChowGroup {P : Chow.Group X → Prop} (h0 : P 0)
    (hof : ∀ (k : ℤ) (a : chowGroup C s k), P (ofChowGroup C s k a))
    (hadd : ∀ a b, P a → P b → P (a + b)) (a : Chow.Group X) : P a := by
  classical
  obtain ⟨b, rfl⟩ := (directSumChowGroupEquiv C s).surjective a
  induction b using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | of k a =>
    have h : directSumChowGroupEquiv C s (DirectSum.of (fun k => chowGroup C s k) k a) =
        ofChowGroup C s k a := DirectSum.toAddMonoid_of (ofChowGroup C s) k a
    rw [h]
    exact hof k a
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-- The component of dimension `k + r` of `totalMap` applied to `a` is `φ k` applied to the
component of dimension `k` of `a`. -/
theorem classComponent_totalMap (k : ℤ) (a : Chow.Group X) :
    classComponent C t (k + (r : ℤ)) (totalMap C s t r φ a) = φ k (classComponent C s k a) := by
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hof l a =>
    rw [totalMap_ofChowGroup]
    by_cases h : l = k
    · subst h
      rw [classComponent_ofChowGroup, classComponent_ofChowGroup]
    · rw [classComponent_ofChowGroup_of_ne C s h, map_zero,
        classComponent_ofChowGroup_of_ne C t (fun h' => h (by omega))]
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- A class in the total Chow group all of whose graded components vanish is zero. -/
theorem eq_zero_of_classComponent {a : Chow.Group X} (h : ∀ k, classComponent C s k a = 0) :
    a = 0 := by
  classical
  obtain ⟨b, rfl⟩ := (directSumChowGroupEquiv C s).surjective a
  have key (l : ℤ) (b : ⨁ k : ℤ, chowGroup C s k) :
      classComponent C s l (directSumChowGroupEquiv C s b) = b l := by
    induction b using DirectSum.induction_on with
    | zero => simp
    | of k a =>
      have h : directSumChowGroupEquiv C s (DirectSum.of (fun k => chowGroup C s k) k a) =
          ofChowGroup C s k a := DirectSum.toAddMonoid_of (ofChowGroup C s) k a
      rw [h]
      by_cases h : k = l
      · subst h
        rw [classComponent_ofChowGroup, DirectSum.of_eq_same]
      · rw [classComponent_ofChowGroup_of_ne C s h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    | add a b ha hb => rw [map_add, map_add, ha, hb, DirectSum.add_apply]
  have hb : b = 0 := DFinsupp.ext fun l => (key l b).symm.trans (h l)
  rw [hb, map_zero]

/-- If each `φ k` is bijective, then so is `totalMap`. -/
theorem totalMap_bijective (hφ : ∀ k, Function.Bijective (φ k)) :
    Function.Bijective (totalMap C s t r φ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    refine eq_zero_of_classComponent C s fun k => (hφ k).1 ?_
    rw [← classComponent_totalMap C s t r φ k a, ha, map_zero, map_zero]
  · intro b
    induction b using induction_ofChowGroup C t with
    | h0 => exact ⟨0, map_zero _⟩
    | hof l b =>
      obtain ⟨k, rfl⟩ : ∃ k, l = k + (r : ℤ) := ⟨l - r, by ring⟩
      obtain ⟨a, rfl⟩ := (hφ k).2 b
      exact ⟨ofChowGroup C s k a, totalMap_ofChowGroup C s t r φ k a⟩
    | hadd a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩

end Total

/-- `ofChowGroup` is compatible with transport of a class along an equality of dimensions. -/
theorem ofChowGroup_cast (C : ChowSituation.{u}) {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S)
    [LocallyOfFiniteType s] {k l : ℤ} (h : k = l) (b : chowGroup C s k) :
    ofChowGroup C s l (h ▸ b) = ofChowGroup C s k b := by
  subst h
  rfl

/-- Over a field there are no Chow groups in negative dimension. -/
theorem chowGroup_eq_zero_of_neg (K : Type u) [Field K] {X : Scheme.{u}}
    (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s] {k : ℤ} (hk : k < 0)
    (a : chowGroup (fieldChowSituation K) s k) : a = 0 := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  have h : α = 0 := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    by_contra hx
    have h1 := (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point _ s k α.val).mp α.property x hx
    have h2 := relativeDimension_nonneg K s x
    omega
  rw [h, map_zero]

/-- Flat inverse image along an affine space bundle over a field, on total Chow groups. -/
theorem isFlatPullbackOperator_totalMap (K : Type u) [Field K] {X V : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian V] (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
    (p : V ⟶ X) [LocallyOfFiniteType p] [Flat p] (r : ℕ) (hp : IsAffineSpaceBundle p r)
    (hr : AlgebraicGeometry.RelativeDimension p r) :
    Chow.IsFlatPullbackOperator p (totalMap (fieldChowSituation K) s (p ≫ s) r fun k =>
      Stacks.Chow.flatPullbackChowOfRelativeDimension (fieldChowSituation K) (p ≫ s) s p rfl r
        hr k) := by
  classical
  refine ⟨inferInstance, fun Z i _ _ => ?_⟩
  have hW : IsAffineSpaceBundle (pullback.snd p i) r :=
    Stacks.Chow.isAffineSpaceBundle_of_isPullback (IsPullback.of_hasPullback p i) hp
  have hint : IsIntegral (pullback p i) :=
    Stacks.Chow.isIntegral_of_isAffineSpaceBundle (pullback.snd p i) r hW
  let C := fieldChowSituation K
  let k : ℤ := Stacks.Chow.relativeDimension C.dimensionFunction s (i (genericPoint Z))
  have hZ : Stacks.Chow.schemeDeltaDimension C (i ≫ s) = (k : EInt) := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint,
      Stacks.Chow.relativeDimension_comp_closedImmersion]
  have hWdim : Stacks.Chow.relativeDimension C.dimensionFunction (p ≫ s)
      ((pullback.fst p i) (genericPoint ↥(pullback p i))) = k + (r : ℤ) := by
    have h1 := Stacks.Chow.schemeDeltaDimension_eq_add_of_isAffineSpaceBundle C
      (pullback.fst p i ≫ p ≫ s) (i ≫ s) (pullback.snd p i) r hW
      (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) hZ
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint,
      Stacks.Chow.relativeDimension_comp_closedImmersion] at h1
    exact WithBotTop.coe_injective h1
  have hsub : Chow.subvarietyClass i = ofChowGroup C s k
      (QuotientAddGroup.mk' _ (Stacks.Chow.cycleAssociatedToClosedSubscheme C s i k)) := by
    rw [ofChowGroup_mk, Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C s i k rfl,
      Chow.subvarietyClass]
  let D : AlgebraicCycle (pullback p i) ℤ :=
    Function.locallyFinsuppWithin.single (genericPoint ↥(pullback p i)) 1
  refine ⟨D, fun x => ⟨fun hx => ⟨1, ?_, ?_⟩, fun hx => ?_⟩, ?_⟩
  · have hxg : x = genericPoint ↥(pullback p i) := by
      rw [genericPoints_eq_singleton] at hx
      exact hx
    subst hxg
    have : IsField ((pullback p i).presheaf.stalk (genericPoint ↥(pullback p i))) :=
      Field.toIsField (pullback p i).functionField
    let := this.toField
    exact_mod_cast Module.length_eq_one _ _
  · have hxg : x = genericPoint ↥(pullback p i) := by
      rw [genericPoints_eq_singleton] at hx
      exact hx
    subst hxg
    simp [D]
  · have hxg : x ≠ genericPoint ↥(pullback p i) := fun h => hx (by
      rw [genericPoints_eq_singleton]; exact h)
    simp [D, hxg]
  · rw [hsub, totalMap_ofChowGroup, Stacks.Chow.flatPullbackChowOfRelativeDimension_mk,
      ofChowGroup_mk, Stacks.Chow.flatPullback_cycleAssociatedToClosedSubscheme C (p ≫ s) s p rfl
        r hr k i hZ, Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C (p ≫ s)
        (pullback.fst p i) _ hWdim]
    congr 1
    rw [map_height_eq_map_relativeDimension K (pullback.fst p i ≫ p ≫ s) (p ≫ s)]
    apply Function.locallyFinsuppWithin.ext
    intro x
    by_cases hx : x ∈ Set.range (pullback.fst p i)
    · obtain ⟨z, rfl⟩ := hx
      rw [map_apply_of_isClosedImmersion _ _ _
        (Stacks.Chow.relativeDimension_comp_closedImmersion C.dimensionFunction
          (pullback.fst p i) (p ≫ s)) _ z]
      by_cases hz : z = genericPoint ↥(pullback p i)
      · subst hz
        simp [D]
      · have hz' : (pullback.fst p i) z ≠ (pullback.fst p i) (genericPoint ↥(pullback p i)) :=
          fun h => hz ((pullback.fst p i).isClosedEmbedding.injective h)
        simp [D, hz, hz']
    · rw [map_apply_of_notMem_range _ _ _ _ x hx]
      have hx' : x ≠ (pullback.fst p i) (genericPoint ↥(pullback p i)) :=
        fun h => hx ⟨_, h.symm⟩
      simp [hx']

/-- Fulton, Theorem 3.3(a): flat pullback to a vector bundle is an isomorphism. -/
theorem vectorBundlePullbackInput : VectorBundlePullbackInput.{u} := by
  intro K _ X V _ _ s _ E r p hE hp
  have hE' : FinLocFreeOfRank E r := (hasRank_iff E r).mp hE
  have hEf := finLocFree_of_rank hE'
  have hG : FinLocFreeOfRank (dualSheaf E) r := isFiniteLocallyFreeOfRank_dualSheaf E r hE'
  have hGf := finLocFree_of_rank hG
  have hGq : (dualSheaf E).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree _
  obtain ⟨c, hc⟩ := exists_iso_vectorBundle E hp
  let p₀ := Scheme.Modules.vectorBundleToBase X (dualSheaf E)
  have hb₀ := Stacks.Chow.isAffineSpaceBundle_vectorBundleToBase (dualSheaf E) r
  have hb : IsAffineSpaceBundle p r := Stacks.Chow.isAffineSpaceBundle_of_isPullback
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hc⟩ :
      IsPullback c.hom p p₀ (𝟙 X)) hb₀
  have h1 := Stacks.Chow.locallyOfFiniteType_vectorBundleToBase (dualSheaf E) r
  have h2 := Stacks.Chow.flat_vectorBundleToBase (dualSheaf E) r
  have h3 := Stacks.Chow.relativeDimension_vectorBundleToBase (dualSheaf E) r
  have h4 := Stacks.Chow.locallyOfFiniteType_of_isAffineSpaceBundle p r hb
  have h5 := Stacks.Chow.flat_of_isAffineSpaceBundle p r hb
  have h6 := Stacks.Chow.relativeDimension_of_isAffineSpaceBundle p r hb
  let s' : X ⟶ (fieldChowSituation K).S := s
  have hs' : LocallyOfFiniteType s' := ‹LocallyOfFiniteType s›
  let φ (k : ℤ) := Stacks.Chow.flatPullbackChowOfRelativeDimension (fieldChowSituation K)
    (p ≫ s') s' p rfl r h6 k
  have hφ (k : ℤ) : Function.Bijective (φ k) :=
    Stacks.Chow.flatPullbackChow_bijective_of_isIso_comp (fieldChowSituation K) (p ≫ s')
      (p₀ ≫ s') s' p p₀ c.hom hc rfl rfl r h6 h3 k _ _
      (Stacks.Chow.flatPullbackChow_bijective_vectorBundleToBase (fieldChowSituation K) s'
        (dualSheaf E) r k)
  let F := totalMap (fieldChowSituation K) s' (p ≫ s') r φ
  refine ⟨AddEquiv.ofBijective F (totalMap_bijective _ s' (p ≫ s') r φ hφ), ?_, ?_, ?_⟩
  · exact isFlatPullbackOperator_totalMap K s' p r hb h6
  · intro k
    rw [← range_ofChowGroup K s' k, ← range_ofChowGroup K (p ≫ s') (k + r)]
    ext b
    constructor
    · rintro ⟨-, ⟨a, rfl⟩, rfl⟩
      have hkr : (k : ℤ) + (r : ℤ) = ((k + r : ℕ) : ℤ) := (Nat.cast_add k r).symm
      refine ⟨hkr ▸ φ k a, ?_⟩
      exact (ofChowGroup_cast _ _ hkr _).trans (totalMap_ofChowGroup _ s' (p ≫ s') r φ k a).symm
    · rintro ⟨b, rfl⟩
      revert b
      rw [Nat.cast_add]
      intro b
      obtain ⟨a, rfl⟩ := (hφ k).2 b
      exact ⟨_, ⟨a, rfl⟩, totalMap_ofChowGroup _ s' (p ≫ s') r φ k a⟩
  · intro k hk
    have key (m l : ℤ) (hm : m = l + (r : ℤ)) (hl : l < 0)
        (b : chowGroup (fieldChowSituation K) (p ≫ s') m) :
        ofChowGroup (fieldChowSituation K) (p ≫ s') m b = 0 := by
      subst hm
      obtain ⟨a, rfl⟩ := (hφ l).2 b
      rw [chowGroup_eq_zero_of_neg K s' hl a, map_zero, map_zero]
    rw [← range_ofChowGroup K (p ≫ s') k, eq_bot_iff]
    rintro - ⟨b, rfl⟩
    exact key k (k - r) (by ring) (by omega) b

end TasepSchubert.Bridge
