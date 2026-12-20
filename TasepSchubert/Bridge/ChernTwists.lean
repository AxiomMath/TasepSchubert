/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClassTensor
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRule
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleComm
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleRankOne
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleTensor
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ChernFamily
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.FirstChernClassDual
public import TasepSchubert.Bridge.ChernFamilyComparison
public import TasepSchubert.Bridge.FirstChernOperator
public import TasepSchubert.Bridge.GradedCap
public import TasepSchubert.Bridge.ProjectiveFormula
public import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Bridge.VectorBundlePullback

/-!
# Dual and line-tensor formulas for Chern operators

The graded formulas for tensoring a vector bundle by a line bundle give identities of
endomorphisms of the total Chow group, with no degree transports and no division by a class.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (ChowSituation chowGroup chowGroupCast fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.Chow.GenuineChern (chernCap chernFamily chernCap_sheafTensor
  isFiniteLocallyFreeOfRank_sheafTensor)
open Stacks.SheafOfModules.Tensor (sheafTensor)

universe u

variable (C : ChowSituation.{u}) {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S)
  [LocallyOfFiniteType s]

private theorem ofChowGroup_chowGroupCast {k m : ℤ} (h : k = m) (a : chowGroup C s k) :
    ofChowGroup C s m (chowGroupCast C s h a) = ofChowGroup C s k a := by
  subst h
  rfl

/-- The tensor formula of Stacks 02UD, assembled on total Chow homology. -/
theorem chernTensor (E : X.Modules) (r : ℕ) [FinLocFreeOfRank E r]
    (L : X.Modules) [Invertible L] (i : Fin (r + 1)) :
    letI : FinLocFreeOfRank (((sheafTensor X.sheaf).obj E).obj L) r :=
      isFiniteLocallyFreeOfRank_sheafTensor E r L
    gradedCapTotal C s (chernFamily C s (((sheafTensor X.sheaf).obj E).obj L) r) i =
      ∑ j ∈ Finset.range (i.val + 1), (r - i.val + j).choose j •
        (gradedCapTotal C s (chernFamily C s E r) (i.val - j) * firstChernTotal C s L ^ j) := by
  let T : X.Modules := ((sheafTensor X.sheaf).obj E).obj L
  let : FinLocFreeOfRank T r := isFiniteLocallyFreeOfRank_sheafTensor E r L
  let A := gradedCapTotal C s (chernFamily C s E r)
  let H := firstChernTotal C s L
  let f (j : ℕ) : AddMonoid.End (Chow.Group X) := (r - i.val + j).choose j •
    (A (i.val - j) * H ^ j)
  change gradedCapTotal C s (chernFamily C s T r) i = ∑ j ∈ Finset.range (i.val + 1), f j
  ext a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof k a =>
    have hsum : (∑ j ∈ Finset.range (i.val + 1), f j) (ofChowGroup C s k a) =
        ∑ j ∈ Finset.range (i.val + 1), f j (ofChowGroup C s k a) :=
      AddMonoidHom.finsetSum_apply _ _ _
    rw [hsum, gradedCapTotal_ofChowGroup, chernFamily,
      Stacks.Chow.chernCapFamilyOnChow_of_le C (chernCap C) s T r k (by omega : i.val ≤ r)]
    rw [chernCap_sheafTensor C s E r L k i a, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ofChowGroup C s _ (_ • _) = (r - i.val + j.val).choose j.val •
      A (i.val - j.val) ((H ^ j.val) (ofChowGroup C s k a))
    dsimp only [H, A]
    rw [firstChernTotal_pow_ofChowGroup C s L j.val k (k - (j.val : ℤ)) (by omega),
      gradedCapTotal_ofChowGroup, chernFamily,
      Stacks.Chow.chernCapFamilyOnChow_of_le C (chernCap C) s E r _
        (by omega : i.val - j.val ≤ r)]
    rw [map_zsmul, natCast_zsmul]
    congr 1
    exact ofChowGroup_chowGroupCast C s _ _

/-- The top Chern operator after twisting by a line (Stacks 02UD).
Each term applies the indicated power of the first Chern operator before the Chern operator. -/
theorem chernTopTensor (E : X.Modules) (r : ℕ) [FinLocFreeOfRank E r]
    (L : X.Modules) [Invertible L] :
    letI : FinLocFreeOfRank (((sheafTensor X.sheaf).obj E).obj L) r :=
      isFiniteLocallyFreeOfRank_sheafTensor E r L
    gradedCapTotal C s (chernFamily C s (((sheafTensor X.sheaf).obj E).obj L) r) r =
      ∑ i ∈ Finset.range (r + 1), gradedCapTotal C s (chernFamily C s E r) i *
        firstChernTotal C s L ^ (r - i) := by
  let : FinLocFreeOfRank (((sheafTensor X.sheaf).obj E).obj L) r :=
    isFiniteLocallyFreeOfRank_sheafTensor E r L
  let A := gradedCapTotal C s (chernFamily C s E r)
  let H := firstChernTotal C s L
  have h := chernTensor C s E r L (Fin.last r)
  simp only [Fin.val_last, Nat.sub_self, zero_add, Nat.choose_self, one_nsmul] at h
  refine h.trans ?_
  rw [← Finset.sum_range_reflect (fun i => A i * H ^ (r - i)) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  change A (r - i) * H ^ i = A (r + 1 - 1 - i) * H ^ (r - (r + 1 - 1 - i))
  rw [show r + 1 - 1 - i = r - i by omega, show r - (r - i) = i by omega]

/-- The first Chern operator is additive on the tensor product of two lines (Stacks 02SP). -/
theorem firstChernTotal_tensor (L M : X.Modules) [Invertible L] [Invertible M] :
    firstChernTotal C s (Scheme.Modules.tensorObj L M) =
      firstChernTotal C s L + firstChernTotal C s M := by
  ext a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof k a =>
    obtain ⟨d, rfl⟩ : ∃ d : ℤ, k = d + 1 := ⟨k - 1, by omega⟩
    change firstChernTotal C s (Scheme.Modules.tensorObj L M) (ofChowGroup C s _ a) =
      firstChernTotal C s L (ofChowGroup C s _ a) + firstChernTotal C s M (ofChowGroup C s _ a)
    rw [firstChernTotal_ofChowGroup, firstChernTotal_ofChowGroup, firstChernTotal_ofChowGroup,
      ← map_add, Stacks.Chow.firstChernClassCapChow_tensorObj]

/-- Dualizing a line negates its divisor first Chern operator (Stacks 0FA5 in rank one). -/
theorem firstChernOperator_dual (K : Type u) [Field K]
    (p : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType p]
    {L : X.Modules} {a : AddMonoid.End (Chow.Group X)} (ha : Chow.IsFirstChernOperator L a) :
    Chow.IsFirstChernOperator (dualSheaf L) (-a) := by
  let := invertible_of_hasRank ha.1
  let := Stacks.Chow.GenuineChern.isInvertible_dualSheaf L
  rw [eq_firstChernTotal K p L ha, ← firstChernTotal_dual _ p L]
  apply isFirstChernOperator_firstChernTotal K p
  exact (hasRank_iff _ 1).mpr
    (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf L 1
      ((hasRank_iff L 1).mp ha.1))

/-- The sum of the divisor operators for two lines is the divisor operator of their tensor. -/
theorem firstChernOperator_tensor (K : Type u) [Field K]
    (p : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType p]
    {L M : X.Modules} {a b : AddMonoid.End (Chow.Group X)}
    (ha : Chow.IsFirstChernOperator L a) (hb : Chow.IsFirstChernOperator M b) :
    Chow.IsFirstChernOperator (Scheme.Modules.tensorObj L M) (a + b) := by
  let := invertible_of_hasRank ha.1
  let := invertible_of_hasRank hb.1
  rw [eq_firstChernTotal K p L ha, eq_firstChernTotal K p M hb,
    ← firstChernTotal_tensor _ p L M]
  apply isFirstChernOperator_firstChernTotal K p
  exact (hasRank_iff _ 1).mpr
    (Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible X _ inferInstance)

/-- The first coefficient of a line bundle's higher Chern family is its divisor operator. -/
theorem chernTotal_one_of_line (L : X.Modules) [Invertible L] [FinLocFreeOfRank L 1] :
    chernTotal C s L 1 1 = firstChernTotal C s L := by
  ext a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof k a =>
    obtain ⟨d, rfl⟩ : ∃ d : ℤ, k = d + 1 := ⟨k - 1, by omega⟩
    change chernTotal C s L 1 (1 : Fin 2) (ofChowGroup C s _ a) = _
    rw [chernTotal_ofChowGroup, Stacks.Chow.GenuineChern.chernCap_one_eq_invCap,
      firstChernTotal_ofChowGroup]
    exact firstChernTotal_aux C s L (show d + 1 - (1 : ℤ) = d from add_sub_cancel_right d 1) _ a

/-- In any project Chern family for a line, the first coefficient is a divisor operator. -/
theorem isFirstChernOperator_chernFamily_one (K : Type u) [Field K]
    (p : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType p] {L : X.Modules}
    {A : ℕ → AddMonoid.End (Chow.Group X)} (ha : Chow.IsChernFamily p L 1 A) :
    Chow.IsFirstChernOperator L (A 1) := by
  have hr := (ha.choose_spec.1 0).1
  let := invertible_of_hasRank hr
  let := (hasRank_iff L 1).mp hr
  rw [eq_chernTotal_of_isChernFamily K p ha, chernTotal_one_of_line]
  exact isFirstChernOperator_firstChernTotal K p L hr

private theorem chernTotal_commute_firstChernTotal (E : X.Modules) (r : ℕ) [FinLocFreeOfRank E r]
    (L : X.Modules) [Invertible L] (i : Fin (r + 1)) :
    Commute (chernTotal C s E r i) (firstChernTotal C s L) := by
  let : FinLocFreeOfRank L 1 :=
    Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible X L inferInstance
  rw [← chernTotal_one_of_line C s L]
  change chernTotal C s E r i * chernTotal C s L 1 (1 : Fin 2) =
    chernTotal C s L 1 (1 : Fin 2) * chernTotal C s E r i
  ext a
  change chernTotal C s E r i (chernTotal C s L 1 (1 : Fin 2) a) =
    chernTotal C s L 1 (1 : Fin 2) (chernTotal C s E r i a)
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof k a =>
    simp only [chernTotal_ofChowGroup]
    rw [Stacks.Chow.GenuineChern.chernCap_chernCap_comm]
    exact ofChowGroup_chowGroupCast C s _ _

/-- Stacks 0FA5 for any two witnesses of the constant-rank Chern-family specification. -/
theorem chernDual (K : Type u) [Field K] (p : X ⟶ (fieldChowSituation K).S)
    [LocallyOfFiniteType p] {E : X.Modules} {r : ℕ}
    {A B : ℕ → AddMonoid.End (Chow.Group X)}
    (ha : Chow.IsChernFamily p E r A) (hb : Chow.IsChernFamily p (dualSheaf E) r B) (j : ℕ) :
    B j = ((-1 : ℤ) ^ j) • A j := by
  let : FinLocFreeOfRank E r := (hasRank_iff E r).mp (ha.choose_spec.1 0).1
  let := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf E r
    (inferInstance : FinLocFreeOfRank E r)
  rw [eq_chernTotal_of_isChernFamily K p ha, eq_chernTotal_of_isChernFamily K p hb, chernTotal_dual]

/-- The top-class twist for arbitrary project witnesses, with the line power on the left.
This is the polynomial form of `ω^r c(E; 1/ω)`; it also includes rank zero. -/
theorem chernFamilyTopTensor (K : Type u) [Field K] (p : X ⟶ (fieldChowSituation K).S)
    [LocallyOfFiniteType p] {E L : X.Modules} {r : ℕ}
    {A B : ℕ → AddMonoid.End (Chow.Group X)} {c : AddMonoid.End (Chow.Group X)}
    (ha : Chow.IsChernFamily p E r A)
    (hb : Chow.IsChernFamily p (Scheme.Modules.tensorObj E L) r B)
    (hc : Chow.IsFirstChernOperator L c) :
    B r = ∑ i ∈ Finset.range (r + 1), c ^ (r - i) * A i := by
  let C := fieldChowSituation K
  let := invertible_of_hasRank hc.1
  let : FinLocFreeOfRank E r := (hasRank_iff E r).mp (ha.choose_spec.1 0).1
  let : FinLocFreeOfRank (Scheme.Modules.tensorObj E L) r :=
    (hasRank_iff _ r).mp (hb.choose_spec.1 0).1
  rw [eq_chernTotal_of_isChernFamily K p ha, eq_chernTotal_of_isChernFamily K p hb,
    eq_firstChernTotal K p L hc]
  refine (chernTopTensor C p E r L).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (chernTotal_commute_firstChernTotal C p E r L
    ⟨i, Finset.mem_range.mp hi⟩).pow_right (r - i)

end TasepSchubert.Bridge
