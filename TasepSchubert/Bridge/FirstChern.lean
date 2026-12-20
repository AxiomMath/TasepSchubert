/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernCapClosedImmersionInvertible
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDominantPushforward
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.ChernCapFactors
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCotangentCut
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.StalkBasisGenericPoint
public import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
public import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Bridge.RationalEquivalence

/-!
# First Chern operators

Divisors of rational sections are the Stacks divisors of meromorphic sections, and the Stacks
first Chern class of an invertible module is a first Chern operator on total Chow groups.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Chow (ChowSituation chowGroup fieldChowSituation weilDivisorAlgebraicCycle
  weilDivisorCoeff_genericPoint weilDivisorCoeff_eq_zero_of_coheight_ne_one)
open Stacks.Divisors (IsTrivializedNear IsStalkBasis IsCoordinateAt toGenericStalk
  toGenericStalk_germ genericPoint_mem_of_mem orderOfVanishing_eq
  weilDivisorOfMeromorphicSection)
open scoped DirectSum

universe u

/-- The invertibility predicate of the Stacks library. -/
abbrev Invertible {X : Scheme.{u}} (L : X.Modules) : Prop :=
  AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L

/-- A module of constant rank one is invertible. -/
theorem invertible_of_hasRank {X : Scheme.{u}} {L : X.Modules} (h : Chow.HasRank L 1) :
    Invertible L :=
  Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one X L ((hasRank_iff L 1).mp h)

/-- An invertible module is trivialized on an open neighbourhood of every point. -/
theorem isTrivializedNear {X : Scheme.{u}} (L : X.Modules) [h : Invertible L] (x : X) :
    IsTrivializedNear L x :=
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L := h
  Stacks.Divisors.isTrivializedNear_of_isInvertible L x

section Divisor

variable {Z : Scheme.{u}} [IsIntegral Z] (L : Z.Modules)

/-- An equality of fractions of sections at the generic point holds on a nonempty open. -/
theorem exists_open_of_germ_eq {V U : Z.Opens} (hV : genericPoint Z ∈ V)
    (hU : genericPoint Z ∈ U)
    (a b : Γ(Z, V)) (e : Γ(L, V)) (s : Γ(L, U))
    (h : Z.presheaf.germ V _ hV b • L.presheaf.germ U _ hU s =
      Z.presheaf.germ V _ hV a • L.presheaf.germ V _ hV e) :
    ∃ (W : Z.Opens) (_ : Nonempty W) (i : W ⟶ V) (j : W ⟶ U),
      Z.presheaf.map i.op b • L.presheaf.map j.op s =
        Z.presheaf.map i.op a • L.presheaf.map i.op e := by
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  let j : V ⊓ U ⟶ U := homOfLE inf_le_right
  have hW : genericPoint Z ∈ V ⊓ U := ⟨hV, hU⟩
  let x : Γ(L, V ⊓ U) := Z.presheaf.map i.op b • L.presheaf.map j.op s
  let y : Γ(L, V ⊓ U) := Z.presheaf.map i.op a • L.presheaf.map i.op e
  have key : L.presheaf.germ (V ⊓ U) _ hW x = L.presheaf.germ (V ⊓ U) _ hW y := by
    refine (Stacks.ModuleStalkSpecialization.germ_smul L hW _ _).trans
      (Eq.trans ?_ (Stacks.ModuleStalkSpecialization.germ_smul L hW _ _).symm)
    rw [L.presheaf.germ_res_apply, L.presheaf.germ_res_apply, Z.presheaf.germ_res_apply,
      Z.presheaf.germ_res_apply]
    exact h
  obtain ⟨W, hηW, k, k', hk⟩ := L.presheaf.germ_eq _ hW hW _ _ key
  obtain rfl := Subsingleton.elim k k'
  refine ⟨W, ⟨⟨_, hηW⟩⟩, k ≫ i, k ≫ j, ?_⟩
  have h1 := Scheme.Modules.map_smul L k (Z.presheaf.map i.op b) (L.presheaf.map j.op s)
  have h2 := Scheme.Modules.map_smul L k (Z.presheaf.map i.op a) (L.presheaf.map i.op e)
  have hk' := h1.symm.trans (hk.trans h2)
  rw [op_comp, op_comp, Z.presheaf.map_comp, L.presheaf.map_comp, L.presheaf.map_comp]
  exact hk'

/-- Fractions of sections agreeing on a nonempty open agree at the generic point. -/
theorem germ_eq_of_open {V U : Z.Opens} (hV : genericPoint Z ∈ V) (hU : genericPoint Z ∈ U)
    (a b : Γ(Z, V)) (e : Γ(L, V)) (s : Γ(L, U))
    {W : Z.Opens} (hW : Nonempty W) (i : W ⟶ V) (j : W ⟶ U)
    (h : Z.presheaf.map i.op b • L.presheaf.map j.op s =
      Z.presheaf.map i.op a • L.presheaf.map i.op e) :
    Z.presheaf.germ V _ hV b • L.presheaf.germ U _ hU s =
      Z.presheaf.germ V _ hV a • L.presheaf.germ V _ hV e := by
  obtain ⟨w, hw⟩ := hW
  have hη : genericPoint Z ∈ W := genericPoint_mem_of_mem hw
  have h' := congrArg (L.presheaf.germ W _ hη) h
  have h'' := (Stacks.ModuleStalkSpecialization.germ_smul L hη _ _).symm.trans
    (h'.trans (Stacks.ModuleStalkSpecialization.germ_smul L hη _ _))
  rw [L.presheaf.germ_res_apply, L.presheaf.germ_res_apply, Z.presheaf.germ_res_apply,
      Z.presheaf.germ_res_apply] at h''
  exact h''

variable [IsLocallyNoetherian Z] [Invertible L]

/-- The divisor of a nonzero meromorphic section is the divisor of a rational section. -/
theorem isRationalSectionDivisor_weilDivisor {t : L.presheaf.stalk (genericPoint Z)}
    (ht : t ≠ 0) :
    Chow.IsRationalSectionDivisor L
      (weilDivisorAlgebraicCycle (weilDivisorOfMeromorphicSection (isTrivializedNear L) t)) := by
  obtain ⟨U, hU, s, rfl⟩ := L.presheaf.exists_germ_eq t
  refine ⟨U, s, ⟨⟨_, hU⟩⟩, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rintro rfl
    exact ht (map_zero _)
  · exact weilDivisorCoeff_eq_zero_of_coheight_ne_one _ hz
  · obtain ⟨V, hzV, e, he⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis L z
    have hηV : genericPoint Z ∈ V.val := genericPoint_mem_of_mem hzV
    have hne : Nonempty V.val := ⟨⟨z, hzV⟩⟩
    have hfrac : IsFractionRing Γ(Z, V.val) Z.functionField :=
      functionField_isFractionRing_of_isAffineOpen Z V.val V.property
    obtain ⟨c, hc⟩ := (he.toGenericStalk (isTrivializedNear L z)).surjective
      (L.presheaf.germ U _ hU s)
    replace hc : c • toGenericStalk L z (L.presheaf.germ V.val z hzV (e.symm 1)) =
      L.presheaf.germ U _ hU s := hc
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Z, V.val)) c
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : Z.germToFunctionField V.val b ≠ 0 := by
      have := (map_ne_zero_iff _ (IsFractionRing.injective Γ(Z, V.val) Z.functionField)).mpr hb0
      exact this
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div, zero_smul] at hc
      exact ht hc.symm
    change (Z.germToFunctionField V.val a / Z.germToFunctionField V.val b) • _ = _ at hc
    refine ⟨V.val, hne, hzV, V.property, (Module.Basis.singleton (Fin 1) Γ(Z, V.val)).map e.symm,
      a, b, ha0, hb0, ?_, ?_⟩
    · have h := orderOfVanishing_eq (Z := PrimeDivisor.ofCoheightOne z hz) (L := L)
        (s := L.presheaf.germ U _ hU s)
        (a := Z.germToFunctionField V.val a / Z.germToFunctionField V.val b)
        (isTrivializedNear L _)
      rw [PrimeDivisor.genericPoint_ofCoheightOne] at h
      rw [← h ⟨_, he, hc.symm⟩]
      have h2 := weilDivisorCoeff_genericPoint (weilDivisorOfMeromorphicSection
        (isTrivializedNear L) (L.presheaf.germ U _ hU s)).val (PrimeDivisor.ofCoheightOne z hz)
      rw [PrimeDivisor.genericPoint_ofCoheightOne] at h2
      exact h2
    · rw [toGenericStalk_germ hzV hηV] at hc
      refine exists_open_of_germ_eq L hηV hU a b _ s ?_
      rw [Module.Basis.map_apply, Module.Basis.singleton_apply, ← hc, smul_smul]
      exact congrArg (· • L.presheaf.germ V.val _ hηV (e.symm 1)) (mul_div_cancel₀ _ hb')

omit [IsIntegral Z] [IsLocallyNoetherian Z] in
/-- The germ of a section over an affine open that is a basis of the sections is a basis of the
stalk. -/
theorem isStalkBasis_germ_of_basis {V : Z.Opens} (hV : IsAffineOpen V) {z : Z} (hz : z ∈ V)
    (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) :
    IsStalkBasis L z (L.presheaf.germ V z hz (e 0)) := by
  obtain ⟨V', hz', e', he'⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis L z
  have hF : FinLocFree L := finLocFree_of_rank
    (Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible Z L ‹_›)
  have hQ : L.IsQuasicoherent := inferInstance
  refine he'.of_surjective_smul fun m => ?_
  obtain ⟨s, c, hc, hcm⟩ := Stacks.ModuleStalkSpecialization.exists_germ_smul_eq_germ L hV hz m
  have hu : IsUnit (Z.presheaf.germ V z hz c) := by
    let : Algebra Γ(Z, V) (Z.presheaf.stalk z) := (Z.presheaf.germ V z hz).hom.toAlgebra
    have : IsLocalization.AtPrime (Z.presheaf.stalk z) (hV.primeIdealOf ⟨z, hz⟩).asIdeal :=
      hV.isLocalization_stalk ⟨z, hz⟩
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Z.presheaf.stalk z)
      (hV.primeIdealOf ⟨z, hz⟩).asIdeal c).mpr hc
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hs : s = (e.repr s 0) • e 0 := by
    conv_lhs => rw [← e.sum_repr s]
    simp
  refine ⟨v * Z.presheaf.germ V z hz (e.repr s 0), ?_⟩
  change _ • _ = _
  rw [mul_smul, ← Stacks.ModuleStalkSpecialization.germ_smul, ← hs, ← hcm, smul_smul, hv, one_smul]

omit [IsLocallyNoetherian Z] in
/-- The germ at the generic point of a nonzero section is nonzero. -/
theorem germ_genericPoint_ne_zero {U : Z.Opens} (hU : genericPoint Z ∈ U) {s : Γ(L, U)}
    (hs : s ≠ 0) : L.presheaf.germ U _ hU s ≠ 0 := by
  intro h
  let F : TopCat.Sheaf Ab.{u} Z := ⟨L.presheaf, L.isSheaf⟩
  refine hs (TopCat.Presheaf.section_ext F U s 0 fun y hy => ?_)
  obtain ⟨W, hW, e, he⟩ := isTrivializedNear L y
  obtain ⟨r, hr⟩ := (he y hW).surjective (L.presheaf.germ U y hy s)
  replace hr : r • L.presheaf.germ W y hW e = L.presheaf.germ U y hy s := hr
  have h1 : algebraMap (Z.presheaf.stalk y) Z.functionField r •
      toGenericStalk L y (L.presheaf.germ W y hW e) = 0 := by
    rw [← Stacks.Divisors.toGenericStalk_smul, hr, toGenericStalk_germ hy hU, h]
  have h2 : algebraMap (Z.presheaf.stalk y) Z.functionField r = 0 :=
    ((he y hW).toGenericStalk (isTrivializedNear L y)).injective (h1.trans (zero_smul _ _).symm)
  have h3 : r = 0 :=
    IsFractionRing.injective (Z.presheaf.stalk y) Z.functionField (h2.trans (map_zero _).symm)
  have h4 : L.presheaf.germ U y hy s = 0 := by rw [← hr, h3, zero_smul]
  exact h4.trans (map_zero _).symm

/-- A divisor of a rational section is the divisor of a nonzero meromorphic section. -/
theorem exists_eq_weilDivisor {D : AlgebraicCycle Z ℤ} (hD : Chow.IsRationalSectionDivisor L D) :
    ∃ t : L.presheaf.stalk (genericPoint Z), t ≠ 0 ∧
      D = weilDivisorAlgebraicCycle (weilDivisorOfMeromorphicSection (isTrivializedNear L) t) := by
  obtain ⟨U, s, ⟨u, hu⟩, hs, hD0, hD1⟩ := hD
  have hU : genericPoint Z ∈ U := genericPoint_mem_of_mem hu
  refine ⟨L.presheaf.germ U _ hU s, germ_genericPoint_ne_zero L hU hs, ?_⟩
  apply Function.locallyFinsuppWithin.ext
  intro z
  by_cases hz : Order.coheight z = 1
  · obtain ⟨V, hne, hzV, hV, e, a, b, ha, hb, hDz, W, hW, i, j, hij⟩ := hD1 z hz
    have hηV : genericPoint Z ∈ V := genericPoint_mem_of_mem hzV
    have hb' : Z.germToFunctionField V b ≠ 0 := by
      intro h0
      exact hb (germ_injective_of_isIntegral Z (genericPoint Z) hηV (h0.trans (map_zero _).symm))
    have hg := germ_eq_of_open L hηV hU a b (e 0) s hW i j hij
    have hcoord : IsCoordinateAt L z (L.presheaf.germ U _ hU s)
        (Z.germToFunctionField V a / Z.germToFunctionField V b) := by
      refine ⟨_, isStalkBasis_germ_of_basis L hV hzV e, ?_⟩
      rw [toGenericStalk_germ hzV hηV, div_eq_inv_mul, mul_smul]
      refine Eq.trans ?_ (congrArg ((Z.germToFunctionField V b)⁻¹ • ·) hg)
      exact (inv_smul_smul₀ hb' _).symm
    have h := orderOfVanishing_eq (Z := PrimeDivisor.ofCoheightOne z hz) (L := L)
        (s := L.presheaf.germ U _ hU s)
        (a := Z.germToFunctionField V a / Z.germToFunctionField V b) (isTrivializedNear L _)
    rw [PrimeDivisor.genericPoint_ofCoheightOne] at h
    rw [hDz, ← h hcoord]
    have h2 := weilDivisorCoeff_genericPoint (weilDivisorOfMeromorphicSection
        (isTrivializedNear L) (L.presheaf.germ U _ hU s)).val (PrimeDivisor.ofCoheightOne z hz)
    rw [PrimeDivisor.genericPoint_ofCoheightOne] at h2
    exact h2.symm
  · rw [hD0 z hz]
    exact (weilDivisorCoeff_eq_zero_of_coheight_ne_one _ hz).symm

end Divisor

end TasepSchubert.Bridge
