/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.FirstChernClassDual
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Formula
public import TasepSchubert.Bridge.ProperPushforward

/-!
# Projective bundle calculations on total Chow groups

The total hyperplane endomorphism acts on each homogeneous class by the corresponding Stacks
cap product. This lets us use the graded projective bundle formulas, keeping the degree shifts
inside the comparison maps.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.Chow (ChowSituation chowGroup capPow invCap bundleProjection bundlePullback
  IsLocallyProjectiveTower bundleMap bundleTerm)

universe u

variable (C : ChowSituation.{u})

section Chern

variable {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S) [LocallyOfFiniteType s]
  (L : X.Modules) [Invertible L]

/-- On total Chow groups, passing to the dual of a line bundle negates its first Chern class. -/
theorem firstChernTotal_dual :
    letI := Stacks.Chow.GenuineChern.isInvertible_dualSheaf L
    firstChernTotal C s (dualSheaf L) = -firstChernTotal C s L := by
  let := Stacks.Chow.GenuineChern.isInvertible_dualSheaf L
  ext a
  change firstChernTotal C s (dualSheaf L) a = -firstChernTotal C s L a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hof k a =>
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by omega⟩
    rw [firstChernTotal_ofChowGroup, firstChernTotal_ofChowGroup,
      Stacks.Chow.GenuineChern.firstChernClassCapChow_dualSheaf, map_neg]
  | hadd a b ha hb => simp [map_add, ha, hb, add_comm]

/-- Iterating the total first Chern operator on a homogeneous class is the graded cap power. -/
theorem firstChernTotal_pow_ofChowGroup (i : ℕ) (k m : ℤ) (h : k = m + i)
    (x : chowGroup C s k) :
    (firstChernTotal C s L ^ i) (ofChowGroup C s k x) =
      ofChowGroup C s m (capPow C s (invCap C s L) i k m h x) := by
  induction i generalizing m with
  | zero =>
    obtain rfl : k = m := by simpa using h
    rfl
  | succ i ih =>
    rw [pow_succ']
    change firstChernTotal C s L ((firstChernTotal C s L ^ i) _) = _
    rw [ih (m + 1) (by push_cast at h; omega),
      firstChernTotal_ofChowGroup, Stacks.Chow.capPow_succ_apply']
    rfl

end Chern

section Projective

variable {P S : Scheme.{u}} [IsNoetherian P] [IsNoetherian S]
  (s : S ⟶ C.S) [LocallyOfFiniteType s] (p : P ⟶ S) [IsProper p] [Flat p]
  (n : ℕ) (hd : AlgebraicGeometry.RelativeDimension p n) (H : P.Modules) [Invertible H]

/-- Total flat pullback for the relative-dimension-`n` morphism. -/
noncomputable def pullTotal : Chow.Group S →+ Chow.Group P :=
  totalMap C s (p ≫ s) n (bundlePullback C s (p ≫ s) p rfl n hd)

/-- Graded and total pushforward of a hyperplane power agree. -/
theorem pushTotal_pow_pullTotal_ofChowGroup (i : ℕ) (k m : ℤ) (h : k + n = m + i)
    (a : chowGroup C s k) :
    properPushTotal C s p ((firstChernTotal C (p ≫ s) H ^ i)
      (pullTotal C s p n hd (ofChowGroup C s k a))) =
        ofChowGroup C s m (bundleProjection C s (p ≫ s) p rfl n hd
          (invCap C (p ≫ s) H) i k m h a) := by
  rw [pullTotal, totalMap_ofChowGroup, firstChernTotal_pow_ofChowGroup _ _ _ i _ _ h,
    properPushTotal_ofChowGroup]
  rfl

/-- Hyperplane powers below the fibre dimension integrate to zero. -/
theorem pushTotal_pow_pullTotal_of_lt (i : ℕ) (hi : i < n) (a : Chow.Group S) :
    properPushTotal C s p ((firstChernTotal C (p ≫ s) H ^ i) (pullTotal C s p n hd a)) = 0 := by
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hof k a =>
    rw [pushTotal_pow_pullTotal_ofChowGroup _ _ _ _ _ _ i k (k + n - i) (by omega),
      Stacks.Chow.bundleProjection_eq_zero_of_lt C s _ p rfl n hd _ i hi, map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb, add_zero]

/-- At the fibre dimension the pushforward of a hyperplane power is the identity. -/
theorem pushTotal_pow_pullTotal_self (hP : IsLocallyProjectiveTower n p H) (a : Chow.Group S) :
    properPushTotal C s p ((firstChernTotal C (p ≫ s) H ^ n) (pullTotal C s p n hd a)) = a := by
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hof k a =>
    rw [pushTotal_pow_pullTotal_ofChowGroup _ _ _ _ _ _ n k k rfl,
      hP.bundleProjection_self C s _ rfl hd]
  | hadd a b ha hb => simp only [map_add, ha, hb]

/-- The sum of the hyperplane powers applied to pullbacks of total classes. -/
noncomputable def hyperplaneMap : (Fin (n + 1) → Chow.Group S) →+ Chow.Group P :=
  ∑ i : Fin (n + 1), (firstChernTotal C (p ≫ s) H ^ i.val).comp
    ((pullTotal C s p n hd).comp (Pi.evalAddMonoidHom _ i))

/-- Evaluation of the total hyperplane map. -/
theorem hyperplaneMap_apply (v : Fin (n + 1) → Chow.Group S) :
    hyperplaneMap C s p n hd H v =
      ∑ i : Fin (n + 1),
        (firstChernTotal C (p ≫ s) H ^ i.val) (pullTotal C s p n hd (v i)) := by
  rw [hyperplaneMap, AddMonoidHom.finsetSum_apply]
  rfl

/-- A homogeneous hyperplane summand has its expected shifted degree. -/
theorem hyperplaneTerm_ofChowGroup (i : ℕ) (k : ℤ) (x : chowGroup C s (k + i)) :
    (firstChernTotal C (p ≫ s) H ^ i) (pullTotal C s p n hd (ofChowGroup C s (k + i) x)) =
      ofChowGroup C (p ≫ s) (k + n)
        (bundleTerm C s (p ≫ s) p rfl n hd (invCap C (p ≫ s) H) k i x) := by
  rw [pullTotal, totalMap_ofChowGroup, firstChernTotal_pow_ofChowGroup _ _ _ i _ (k + n) (by ring)]
  rfl

/-- Computing a component of a hyperplane summand only uses one component on the base. -/
theorem classComponent_hyperplaneTerm (i : ℕ) (k : ℤ) (a : Chow.Group S) :
    classComponent C (p ≫ s) (k + n)
        ((firstChernTotal C (p ≫ s) H ^ i) (pullTotal C s p n hd a)) =
      bundleTerm C s (p ≫ s) p rfl n hd (invCap C (p ≫ s) H) k i
        (classComponent C s (k + i) a) := by
  induction a using induction_ofChowGroup C s with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof l a =>
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, l = j + i := ⟨l - i, by ring⟩
    rw [hyperplaneTerm_ofChowGroup]
    by_cases h : j = k
    · subst h
      rw [classComponent_ofChowGroup, classComponent_ofChowGroup]
    · rw [classComponent_ofChowGroup_of_ne C _ (by omega : j + n ≠ k + n),
        classComponent_ofChowGroup_of_ne C _ (by omega : j + i ≠ k + i), map_zero]

/-- The degreewise Stacks hyperplane bases assemble into a basis on total Chow groups. -/
theorem hyperplaneMap_bijective (hP : IsLocallyProjectiveTower n p H) :
    Function.Bijective (hyperplaneMap C s p n hd H) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    funext i
    apply eq_zero_of_classComponent C s
    intro l
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, l = k + i.val := ⟨l - i, by ring⟩
    let w (j : Fin (n + 1)) := classComponent C s (k + j.val) (v j)
    have h := congrArg (classComponent C (p ≫ s) (k + n)) hv
    rw [hyperplaneMap_apply, map_sum, map_zero] at h
    simp only [classComponent_hyperplaneTerm] at h
    have hinj := hP.bundleMap_injective C s _ rfl hd k
    rw [injective_iff_map_eq_zero] at hinj
    have hw : w = 0 := hinj w (by rwa [Stacks.Chow.bundleMap_apply])
    exact congrFun hw i
  · intro a
    induction a using induction_ofChowGroup C (p ≫ s) with
    | h0 => exact ⟨0, map_zero _⟩
    | hadd a b ha hb =>
      obtain ⟨v, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨v + w, map_add _ _ _⟩
    | hof l a =>
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, l = k + n := ⟨l - n, by ring⟩
      obtain ⟨v, rfl⟩ := hP.bundleMap_surjective C (Stacks.Chow.affineBundleSurjectivity C)
        s _ rfl hd k a
      refine ⟨fun i => ofChowGroup C s (k + i.val) (v i), ?_⟩
      rw [hyperplaneMap_apply, Stacks.Chow.bundleMap_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => hyperplaneTerm_ofChowGroup C s p n hd H i k _

end Projective

end TasepSchubert.Bridge
