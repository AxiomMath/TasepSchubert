/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRule
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleShift
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ChernClassDual
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ChernFamily
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.ChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Formula
public import TasepSchubert.Bridge.FirstChernOperator
public import TasepSchubert.Bridge.GradedCap
public import TasepSchubert.Bridge.ProjectiveFormula
public import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Bridge.ProjectiveLinesCompare
public import TasepSchubert.Bridge.ProperPushforward
public import TasepSchubert.Bridge.RationalEquivalence
public import TasepSchubert.Bridge.Segre
public import TasepSchubert.Bridge.VectorBundlePullback
public import TasepSchubert.Defs.Chow
import TasepSchubert.Proof.Chow.SegreComparison

/-!
# Comparing constant-rank Chern families

The Stacks projective-bundle relation on the dual bundle gives the inverse of the Segre series.
Thus the Stacks Chern cap products, assembled by `gradedCapTotal`, satisfy the geometric Chern
specification. The uniqueness theorem for that specification identifies any other witness.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.Chow (ChowSituation chowGroup fieldChowSituation bundle bundleProj bundleTwist)
open Stacks.Chow.GenuineChern (chernCap chernFamily)

universe u

section StacksChern

variable (C : ChowSituation.{u}) {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S)
  [LocallyOfFiniteType s] (E : X.Modules) (r : ℕ) [FinLocFreeOfRank E r]

/-- Stacks Chern cap products on the total Chow group, extended by zero above the rank. -/
noncomputable abbrev chernTotal : ℕ → AddMonoid.End (Chow.Group X) :=
  gradedCapTotal C s (chernFamily C s E r)

/-- The total operator restricts to the Stacks Chern cap product on homogeneous classes. -/
theorem chernTotal_ofChowGroup (k : ℤ) (j : Fin (r + 1)) (a : chowGroup C s k) :
    chernTotal C s E r j (ofChowGroup C s k a) =
      ofChowGroup C s (k - (j : ℕ)) (chernCap C r s E k j a) := by
  rw [gradedCapTotal_ofChowGroup, Stacks.Chow.GenuineChern.chernFamily_apply_of_le C s E r k
    (Nat.le_of_lt_succ j.isLt)]

/-- The total zeroth Chern operator is the identity. -/
theorem chernTotal_zero : chernTotal C s E r 0 = 1 := by
  ext a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hof k a =>
    rw [gradedCapTotal_ofChowGroup, Stacks.Chow.GenuineChern.chernFamily_apply_zero,
      Stacks.Chow.gradedCap_one_apply_zero, ofChowGroup_gradedDegreeCast]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- The total Chern operators vanish above the rank. -/
theorem chernTotal_of_gt {j : ℕ} (hj : r < j) : chernTotal C s E r j = 0 := by
  ext a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hof k a =>
    rw [gradedCapTotal_ofChowGroup]
    dsimp only [chernFamily]
    rw [Stacks.Chow.chernCapFamilyOnChow_of_gt C (chernCap C) s E r k (Nat.not_le.mpr hj),
      AddMonoidHom.zero_apply, map_zero]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- Dualization multiplies the `j`-th total Chern operator by `(-1)^j`. -/
theorem chernTotal_dual (j : ℕ) :
    letI := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf E r
      (inferInstance : FinLocFreeOfRank E r)
    chernTotal C s (dualSheaf E) r j = ((-1 : ℤ) ^ j) • chernTotal C s E r j := by
  let := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf E r
    (inferInstance : FinLocFreeOfRank E r)
  by_cases hj : j ≤ r
  · let l : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    change chernTotal C s (dualSheaf E) r l = ((-1 : ℤ) ^ l.val) • chernTotal C s E r l
    ext a
    induction a using induction_ofChowGroup C s with
    | h0 => simp
    | hof k a =>
      change chernTotal C s (dualSheaf E) r l (ofChowGroup C s k a) =
        ((-1 : ℤ) ^ l.val) • (chernTotal C s E r l (ofChowGroup C s k a))
      rw [chernTotal_ofChowGroup, chernTotal_ofChowGroup,
        Stacks.Chow.GenuineChern.chernCap_dualSheaf, map_zsmul]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  · rw [chernTotal_of_gt C s _ r (by omega : r < j), chernTotal_of_gt C s E r (by omega)]
    exact (smul_zero _).symm

end StacksChern

private theorem mk_moments_mul_eq_one {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (H : AddMonoid.End B) (f : A →+ B) (g : B →+ A)
    (D : ℕ → AddMonoid.End A) (hD₀ : D 0 = 1) (hD : ∀ j, n + 1 < j → D j = 0)
    (hlo : ∀ i < n, ∀ a, g ((H ^ i) (f a)) = 0)
    (htop : ∀ a, g ((H ^ n) (f a)) = a)
    (hrel : ∀ a, ∑ j ∈ Finset.range (n + 2), (H ^ (n + 1 - j)) (f (D j a)) = 0) :
    PowerSeries.mk (R := AddMonoid.End A) (fun q => g.comp ((H ^ (n + q)).comp f)) *
      PowerSeries.mk D = 1 := by
  let S (q : ℕ) : AddMonoid.End A := g.comp ((H ^ (n + q)).comp f)
  have hS₀ : S 0 = 1 := AddMonoidHom.ext htop
  change PowerSeries.mk S * PowerSeries.mk D = 1
  ext1 k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases k with
  | zero => simp [hD₀, hS₀]
  | succ q =>
    rw [ite_eq_right (Nat.succ_ne_zero q)]
    ext a
    have heval (u : ℕ → AddMonoid.End A) : (∑ i ∈ Finset.range (q + 2), u i) a =
        ∑ i ∈ Finset.range (q + 2), u i a := AddMonoidHom.finsetSum_apply _ _ _
    rw [heval]
    change (∑ i ∈ Finset.range (q + 2), S i (D (q + 1 - i) a)) = 0
    have hrefl := Finset.sum_range_reflect (fun j => S (q + 1 - j) (D j a)) (q + 2)
    have hs : (∑ i ∈ Finset.range (q + 2), S i (D (q + 1 - i) a)) =
        ∑ j ∈ Finset.range (q + 2), S (q + 1 - j) (D j a) := by
      rw [← hrefl]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [show q + 2 - 1 = q + 1 by omega, show q + 1 - (q + 1 - i) = i by omega]
    rw [hs]
    let U (j : ℕ) := if j ≤ q + 1 then S (q + 1 - j) (D j a) else 0
    have h₁ : (∑ j ∈ Finset.range (q + 2), S (q + 1 - j) (D j a)) =
        ∑ j ∈ Finset.range (q + 2), U j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (ite_eq_left (by have := Finset.mem_range.mp hj; omega)).symm
    have h₂ : (∑ j ∈ Finset.range (q + 2), U j) = ∑ j ∈ Finset.range (n + 2), U j := calc
      _ = ∑ j ∈ Finset.range (max (q + 2) (n + 2)), U j := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj => ?_
        exact ite_eq_right (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
      _ = _ := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
        have hj' : n + 1 < j := by
          simpa only [Finset.mem_range, Nat.not_lt, Nat.succ_le_iff] using hj
        simp [U, hD j hj', map_zero]
    have hpowers (i : ℕ) (b : B) : (H ^ q) ((H ^ i) b) = (H ^ (q + i)) b := by
      rw [pow_add]
      rfl
    have h₃ := congrArg (fun b => g ((H ^ q) b)) (hrel a)
    simp only [map_sum, map_zero, hpowers] at h₃
    rw [h₁, h₂, ← h₃]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    dsimp only [U]
    split_ifs with h
    · change g ((H ^ (n + (q + 1 - j))) (f (D j a))) = _
      rw [show n + (q + 1 - j) = q + (n + 1 - j) by omega]
    · exact (hlo (q + (n + 1 - j)) (by omega) (D j a)).symm

set_option maxHeartbeats 800000 in
-- Transport the dependent graded relation through the total Chow comparison.
private theorem chernTotal_signed_relation (C : ChowSituation.{u}) {X : Scheme.{u}}
    [IsNoetherian X] (s : X ⟶ C.S) [LocallyOfFiniteType s] (G : X.Modules) (n : ℕ)
    [FinLocFreeOfRank G (n + 1)] [FinLocFree G] [IsNoetherian (bundle G)]
    [IsProper (bundleProj G)] [Flat (bundleProj G)] [Invertible (bundleTwist G)]
    (hd : RelativeDimension (bundleProj G) n) :
    let p := bundleProj G
    let H := firstChernTotal C (p ≫ s) (bundleTwist G)
    let f := pullTotal C s p n hd
    ∀ a, ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
      (H ^ i.val) (f (chernTotal C s G (n + 1) (n + 1 - i.val) a)) = 0 := by
  let p := bundleProj G
  let H := firstChernTotal C (p ≫ s) (bundleTwist G)
  let f := pullTotal C s p n hd
  change ∀ a, ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
      (H ^ i.val) (f (chernTotal C s G (n + 1) (n + 1 - i.val) a)) = 0
  intro a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, smul_add, Finset.sum_add_distrib, ha, hb, add_zero]
  | hof k a =>
    let m : ℤ := k + (n : ℤ) - ((n + 1 : ℕ) : ℤ)
    have hrel := (Stacks.Chow.isChernCapFamily_bundleChernCapFamily G n C s k a).2
    unfold Stacks.Chow.ProjectiveBundleChernRelation at hrel
    have h := congrArg (ofChowGroup C (p ≫ s) m) hrel
    rw [map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [map_zsmul, Stacks.Chow.GenuineChern.projectiveBundleChernTerm_eq_capPow]
    congr 1
    let j : Fin (n + 2) := ⟨n + 1 - i.val, by omega⟩
    change (H ^ i.val) (f (chernTotal C s G (n + 1) j (ofChowGroup C s k a))) = _
    rw [chernTotal_ofChowGroup, Stacks.Chow.GenuineChern.chernCap_succ]
    dsimp only [H, f, pullTotal]
    rw [totalMap_ofChowGroup,
      firstChernTotal_pow_ofChowGroup C (p ≫ s) (bundleTwist G) i.val _ m
        (by dsimp [j, m]; omega)]
    rfl

private theorem mk_eq_one_iff {R : Type*} [Semiring R] (F : ℕ → R) :
    PowerSeries.mk F = 1 ↔ ∀ j, F j = if j = 0 then 1 else 0 := by
  constructor
  · intro h j
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_one] using
      congrArg (PowerSeries.coeff j) h
  · intro h
    ext1 j
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_one] using h j

private theorem areInverse_of_mk_mul {X : Scheme.{u}} [IsNoetherian X]
    {D S : ℕ → AddMonoid.End (Chow.Group X)} (h₀ : D 0 = 1)
    (h : PowerSeries.mk D * PowerSeries.mk S = 1) : Chow.AreInverseChernSegre D S := by
  refine ⟨h₀, fun k => ?_⟩
  have h' := congrArg (PowerSeries.coeff k) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h'
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_one] using h'

/-- The Stacks cap operators satisfy the project's geometric Chern-family specification. -/
theorem isChernFamily_chernTotal (K : Type u) [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s] (E : X.Modules)
    (r : ℕ) [FinLocFreeOfRank E r] :
    Chow.IsChernFamily s E r (chernTotal (fieldChowSituation K) s E r) := by
  classical
  let C := fieldChowSituation K
  have hr : Chow.HasRank E r := (hasRank_iff E r).mpr inferInstance
  cases r with
  | zero =>
    let S (q : ℕ) : AddMonoid.End (Chow.Group X) := if q = 0 then 1 else 0
    let D := chernTotal C s E 0
    have hD₀ : D 0 = 1 := chernTotal_zero C s E 0
    refine ⟨S, fun q => ⟨hr, by simp [S]⟩, areInverse_of_mk_mul hD₀ ?_⟩
    have hD := (mk_eq_one_iff D).2 fun q => by
      by_cases hq : q = 0
      · simpa only [hq, ite_true] using hD₀
      · rw [ite_eq_right hq]
        exact chernTotal_of_gt C s E 0 (Nat.pos_of_ne_zero hq)
    rw [hD, (mk_eq_one_iff S).2 (fun _ => rfl), one_mul]
  | succ n =>
    have hE : FinLocFree E := finLocFree_of_rank (inferInstance : FinLocFreeOfRank E (n + 1))
    let G := dualSheaf E
    have hG := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf E
      (n + 1) (inferInstance : FinLocFreeOfRank E (n + 1))
    have : FinLocFree G := finLocFree_of_rank hG
    let p := bundleProj G
    let M := bundleTwist G
    let L := dualSheaf M
    let j := lineIncl E
    have hp : Chow.IsProjectiveBundleOfLines p E j := isProjectiveBundleOfLines_lineIncl E
    obtain ⟨hpp, hsm, hd, ht⟩ := projectiveTower_of_lines hp n hr
    have : IsLocallyNoetherian (bundle G) := LocallyOfFiniteType.isLocallyNoetherian p
    have : CompactSpace ↥(bundle G) := QuasiCompact.compactSpace_of_compactSpace p
    have : AlgebraicGeometry.IsNoetherian (bundle G) := { }
    have : Invertible M := invertible_of_hasRank ((hasRank_iff M 1).mpr
      (Stacks.Chow.isFiniteLocallyFreeOfRank_bundleTwist G))
    have : Invertible L := invertible_of_hasRank hp.2.1.2.1
    let H := firstChernTotal C (p ≫ s) M
    let f := pullTotal C s p n hd
    let g := properPushTotal C s p
    let D := chernTotal C s E (n + 1)
    let S := segreFromLines K s p n hd (L := L)
    have hsign : -firstChernTotal C (p ≫ s) L = H := by
      rw [firstChernTotal_dual C (p ≫ s) M, neg_neg]
    have hS (q : ℕ) : S q = g.comp ((H ^ (n + q)).comp f) := by
      change g.comp (((-firstChernTotal C (p ≫ s) L) ^ (n + q)).comp f) = _
      rw [hsign]
    have htop := pushTotal_pow_pullTotal_self C s p n hd M
      (Stacks.Chow.isLocallyProjectiveTower_bundle G n)
    have hD₀ : D 0 = 1 := chernTotal_zero C s E (n + 1)
    have hrel (a : Chow.Group X) :
        ∑ j ∈ Finset.range (n + 2), (H ^ (n + 1 - j)) (f (D j a)) = 0 := by
      have h := chernTotal_signed_relation C s G n hd a
      have hsum : ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (n + 1)) •
          (H ^ i.val) (f (D (n + 1 - i.val) a)) = 0 := by
        refine (Finset.sum_congr rfl fun i _ => ?_).trans h
        have hi := i.isLt
        change _ = ((-1 : ℤ) ^ i.val) • (H ^ i.val)
          (f (chernTotal C s (dualSheaf E) (n + 1) (n + 1 - i.val) a))
        rw [chernTotal_dual]
        change _ = ((-1 : ℤ) ^ i.val) • (H ^ i.val)
          (f (((-1 : ℤ) ^ (n + 1 - i.val)) • D (n + 1 - i.val) a))
        rw [map_zsmul, map_zsmul, smul_smul, ← pow_add,
          show i.val + (n + 1 - i.val) = n + 1 by omega]
      rw [← Finset.smul_sum] at hsum
      have hsum' : ∑ i : Fin (n + 2), (H ^ i.val) (f (D (n + 1 - i.val) a)) = 0 := by
        rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;> simpa [h] using hsum
      rw [Fin.sum_univ_eq_sum_range (fun i => (H ^ i) (f (D (n + 1 - i) a)))] at hsum'
      have hrefl := Finset.sum_range_reflect (fun j => (H ^ (n + 1 - j)) (f (D j a))) (n + 2)
      rw [← hrefl]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans hsum'
      have hi' := Finset.mem_range.mp hi
      rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - (n + 1 - i) = i by omega]
    have hInv : PowerSeries.mk S * PowerSeries.mk D = 1 := by
      rw [funext hS]
      exact mk_moments_mul_eq_one n H f g D hD₀ (fun j hj => chernTotal_of_gt C s E _ hj)
        (pushTotal_pow_pullTotal_of_lt C s p n hd M) htop hrel
    have hS₀ : (PowerSeries.mk S).constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hS]
      exact AddMonoidHom.ext htop
    have hinv := PowerSeries.invOfUnit_mul (PowerSeries.mk S) 1 (by simpa using hS₀)
    have hDInv : PowerSeries.mk D = (PowerSeries.mk S).invOfUnit 1 := calc
      _ = ((PowerSeries.mk S).invOfUnit 1 * PowerSeries.mk S) * PowerSeries.mk D := by
        rw [hinv, one_mul]
      _ = _ := by rw [mul_assoc, hInv, mul_one]
    refine ⟨S, isSegreOperator_segreFromLines K s p n hd hp hr ht,
      areInverse_of_mk_mul hD₀ ?_⟩
    rw [hDInv, hinv]

/-- Every witness of the constant-rank specification agrees with the Stacks Chern operators. -/
theorem eq_chernTotal_of_isChernFamily (K : Type u) [Field K] {X : Scheme.{u}}
    [IsNoetherian X] (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
    {E : X.Modules} {r : ℕ} [FinLocFreeOfRank E r] {D : ℕ → AddMonoid.End (Chow.Group X)}
    (hD : Chow.IsChernFamily s E r D) : D = chernTotal (fieldChowSituation K) s E r :=
  hD.unique (isChernFamily_chernTotal K s E r)

end TasepSchubert.Bridge
