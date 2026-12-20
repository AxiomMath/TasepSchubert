/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TasepSchubert.Bridge.ProjectiveBaseChange
public import TasepSchubert.Bridge.ProjectivePullback

/-!
# Segre operators and the projective bundle formula

The pushforward of a hyperplane power defines the Segre operation. On an integral closed
subscheme, flat pullback gives its inverse image and the projection formula moves each cap
onto that projective bundle. Thus the construction has the geometric specification required
on every generator. The constant Segre operation is the identity, so the series has an inverse.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.Chow (ChowSituation fieldChowSituation IsLocallyProjectiveTower)

universe u

/-- The inverse of any normalized total Segre series satisfies the required convolution. -/
theorem exists_inverseChernSegre {X : Scheme.{u}} [IsNoetherian X]
    (seg : ℕ → AddMonoid.End (Chow.Group X)) (hs : seg 0 = 1) :
    ∃ C, Chow.AreInverseChernSegre C seg := by
  classical
  let F := PowerSeries.mk seg
  let G := F.invOfUnit 1
  have hF : F.constantCoeff = 1 := by
    simpa [F, ← PowerSeries.coeff_zero_eq_constantCoeff] using hs
  have hG : G * F = 1 := PowerSeries.invOfUnit_mul F 1 hF
  refine ⟨fun k => G.coeff k, ?_, fun k => ?_⟩
  · change PowerSeries.coeff 0 G = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    simp
  · have h := congrArg (PowerSeries.coeff k) hG
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [F, PowerSeries.coeff_one] using h

section Field

variable (K : Type u) [Field K] {P S : Scheme.{u}} [IsNoetherian P] [IsNoetherian S]
  (s : S ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s] (p : P ⟶ S)
  [IsProper p] [Smooth p] (n : ℕ) (hd : RelativeDimension p n) {E : S.Modules} {L : P.Modules}
  [Invertible L]

local notation "C" => fieldChowSituation K
local notation "c" => firstChernTotal C (p ≫ s) L
local notation "pull" => pullTotal C s p n hd
local notation "push" => properPushTotal C s p

/-- The Segre operation specified by a power of the dual tautological line. -/
noncomputable def segreFromLines (q : ℕ) : AddMonoid.End (Chow.Group S) :=
  (push).comp (((-c) ^ (n + q)).comp pull)

omit [AlgebraicGeometry.IsNoetherian S] [IsProper p] in
private theorem properPushTotal_negChern_pow {Z : Scheme.{u}} [IsNoetherian Z]
    (j : Z ⟶ P) [IsProper j] [Invertible ((Scheme.Modules.pullback j).obj L)]
    (k : ℕ) (a : Chow.Group Z) :
    ((-c) ^ k) (properPushTotal C (p ≫ s) j a) =
      properPushTotal C (p ≫ s) j
        (((-firstChernTotal C (j ≫ p ≫ s) ((Scheme.Modules.pullback j).obj L)) ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change -(c (((-c) ^ k) _)) = properPushTotal C (p ≫ s) j
      (-(firstChernTotal C (j ≫ p ≫ s) ((Scheme.Modules.pullback j).obj L) _))
    rw [ih, map_neg, properPushTotal_firstChernTotal]
    rfl

/-- The pushforward construction satisfies Fulton's specification on every integral generator. -/
theorem isSegreOperator_segreFromLines {j : L ⟶ (Scheme.Modules.pullback p).obj E}
    (hp : Chow.IsProjectiveBundleOfLines p E j) (hr : Chow.HasRank E (n + 1))
    (ht : IsLocallyProjectiveTower n p (dualSheaf L)) (q : ℕ) :
    Chow.IsSegreOperator s E (n + 1) q (segreFromLines K s p n hd (L := L) q) := by
  refine ⟨hr, ?_⟩
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  intro Z i _ _
  let m := pullback.fst p i
  let t := pullback.snd p i
  obtain ⟨hint, hpre⟩ := isIntegralPreimagePullback_pullTotal C s p n hd ht Z i
  have : IsLocallyNoetherian (pullback p i) := LocallyOfFiniteType.isLocallyNoetherian m
  have : CompactSpace ↥(pullback p i : Scheme) := QuasiCompact.compactSpace_of_compactSpace m
  have : AlgebraicGeometry.IsNoetherian (pullback p i) := { }
  let L' := (Scheme.Modules.pullback m).obj L
  have hL' : Invertible L' := Stacks.Chow.isInvertible_presheaf_modulePullback L m
  have hP' := isProjectiveBundleOfLines_baseChange j (IsPullback.of_hasPullback p i) hp
  have hw : t ≫ i = m ≫ p := pullback.condition.symm
  refine ⟨pullback p i, inferInstance, hint, t, inferInstance, L', _,
    firstChernTotal C (m ≫ p ≫ s) L', properPushTotal C s (t ≫ i), hP',
    isFirstChernOperator_firstChernTotal K _ _ hP'.2.1.2.1,
    isProperPushforwardOperator_properPushTotal _ K s, ?_⟩
  change push (((-c) ^ (n + q)) (pull (Chow.subvarietyClass i))) = _
  rw [hpre, ← properPushTotal_subvarietyClass_id C (p ≫ s) m,
    properPushTotal_negChern_pow, properPushTotal_comp]
  have cong (a b : pullback p i ⟶ S) [IsProper a] [IsProper b] (h : a = b) :
      properPushTotal C s a = properPushTotal C s b := by subst h; rfl
  rw [cong _ _ hw]
  rfl

end Field

/-- The projective bundle formula for the total Chow group, with the line convention. -/
theorem projectiveFormulaInput : ProjectiveFormulaInput := by
  intro S P _ _ s _ _ p E L j hp r hr hE
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨hpp, hsm, hd, ht⟩ := projectiveTower_of_lines hp n hE
  let C := fieldChowSituation ℂ
  let t : S ⟶ C.S := s
  have : LocallyOfFiniteType t := ‹LocallyOfFiniteType s›
  have hL := invertible_of_hasRank hp.2.1.2.1
  let c := firstChernTotal C (p ≫ t) L
  let H := dualSheaf L
  have : Invertible H := Stacks.Chow.GenuineChern.isInvertible_dualSheaf L
  have hsign : -c = firstChernTotal C (p ≫ t) H := (firstChernTotal_dual C (p ≫ t) L).symm
  let seg := segreFromLines ℂ t p n hd (L := L)
  have hs0 : seg 0 = 1 := by
    ext a
    change properPushTotal C t p (((-c) ^ (n + 0)) (pullTotal C t p n hd a)) = a
    rw [hsign, Nat.add_zero, pushTotal_pow_pullTotal_self _ _ _ _ _ H ht]
  obtain ⟨cc, hcc⟩ := exists_inverseChernSegre seg hs0
  refine ⟨hpp, c, cc, seg, pullTotal C t p n hd, properPushTotal C t p, inferInstance,
    isFirstChernOperator_firstChernTotal ℂ _ L hp.2.1.2.1,
    isIntegralPreimagePullback_pullTotal C t p n hd ht,
    isProperPushforwardOperator_properPushTotal _ ℂ t,
    isSegreOperator_segreFromLines ℂ t p n hd hp hE ht, hcc, ?_, ?_, fun _ _ => rfl⟩
  · intro a
    obtain ⟨v, hv⟩ := (hyperplaneMap_bijective C t p n hd H ht).2 a
    rw [hsign]
    simp_rw [← hyperplaneMap_apply]
    exact ⟨v, hv, fun _ h => (hyperplaneMap_bijective C t p n hd H ht).1 (h.trans hv.symm)⟩
  · intro a k hk
    rw [hsign]
    exact pushTotal_pow_pullTotal_of_lt C t p n hd H k hk a

end TasepSchubert.Bridge
