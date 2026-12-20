/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineBundleIrreducible
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocal.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.PseudoMorphism
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import TasepSchubert.Bridge.ProjectiveFormula
public import TasepSchubert.Bridge.ProjectiveLinesCompare

/-!
# Integral preimages under projective bundles

We use the argument of advanced-ag's `Ch03/ProjectiveBundleVariety` for irreducibility, in the
form needed here for arbitrary locally projective towers. After base change to an integral
closed subscheme the preimage is still smooth over the base and hence reduced. The graded flat
pullback formula therefore gives one copy of this integral preimage in total Chow groups.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Chow (ChowSituation IsProjectiveTower IsLocallyProjectiveTower)

universe u

private theorem irreducible_projectiveTower {n : ℕ} {P S : Scheme.{u}}
    {p : P ⟶ S} {H : P.Modules}
    (h : IsProjectiveTower n p H) [IrreducibleSpace S] : IrreducibleSpace P := by
  cases h with
  | zero p _ _ _ =>
    have hs := (asIso p).inv.homeomorph.surjective
    rw [irreducibleSpace_def, Set.top_eq_univ, ← Set.image_univ_of_surjective hs]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (asIso p).inv.continuous.continuousOn
  | succ n p H hp t hD hq htower haff =>
    let W := Stacks.Chow.zeroSchemeComplement P H t
    have : IrreducibleSpace W := Stacks.Chow.irreducibleSpace_of_isAffineSpaceBundle _ _ haff
    have hirr : IsIrreducible (W : Set P) := by
      rw [← W.range_ι, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ W.ι.continuous.continuousOn
    have hW : Dense (W : Set P) := dense_of_isSchemeTheoreticallyDense _
      (Stacks.CartierAffineLocal.isSchemeTheoreticallyDense_supportCompl _ hD.1)
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hW.closure_eq]
    exact hirr.closure

/-- A smooth locally projective tower over an integral scheme is integral. -/
theorem integral_locallyProjectiveTower {n : ℕ} {P S : Scheme.{u}} {p : P ⟶ S} {H : P.Modules}
    (h : IsLocallyProjectiveTower n p H) [Smooth p] [IsIntegral S] : IsIntegral P := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨U, hx, hU⟩ := h x
  have hirr : IsIrreducible (U : Set S) :=
    ⟨⟨x, hx⟩, (IrreducibleSpace.isIrreducible_univ S).isPreirreducible.open_subset U.isOpen
      (Set.subset_univ _)⟩
  have : IrreducibleSpace U := Subtype.irreducibleSpace hirr
  have hO := irreducible_projectiveTower hU
  let O := p ⁻¹ᵁ U
  have hirrO : IsIrreducible (O : Set P) := by
    rw [← O.range_ι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ O.ι.continuous.continuousOn
  have hd : Dense (O : Set P) := by
    rw [dense_iff_inter_open]
    rintro A hA ⟨z, hz⟩
    obtain ⟨_, ⟨⟨w, hw, rfl⟩, hwU⟩⟩ := nonempty_preirreducible_inter (p.isOpenMap A hA)
      U.isOpen ⟨_, z, hz, rfl⟩ ⟨x, hx⟩
    exact ⟨w, hw, hwU⟩
  have : IrreducibleSpace P := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_eq]
    exact hirrO.closure
  have := isReduced_of_smooth p
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Total flat pullback for a smooth locally projective tower sends the class of an integral
closed subscheme to the class of its integral scheme-theoretic preimage. -/
theorem isIntegralPreimagePullback_pullTotal (C : ChowSituation.{u}) {P S : Scheme.{u}}
    [IsNoetherian P] [IsNoetherian S] (s : S ⟶ C.S) [LocallyOfFiniteType s] (p : P ⟶ S)
    [IsProper p] [Smooth p] (n : ℕ) (hd : RelativeDimension p n) {H : P.Modules}
    (hP : IsLocallyProjectiveTower n p H) :
    Chow.IsIntegralPreimagePullback p (pullTotal C s p n hd) := by
  classical
  intro Z i _ _
  have hint := integral_locallyProjectiveTower (hP.pullback i)
  let k := Stacks.Chow.relativeDimension C.dimensionFunction s (i (genericPoint Z))
  have hZ : Stacks.Chow.schemeDeltaDimension C (i ≫ s) = (k : EInt) := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint,
      Stacks.Chow.relativeDimension_comp_closedImmersion]
  have hW := Stacks.Chow.schemeDeltaDimension_pullback_snd_comp C s p n hd i (fun V => by
    have hV : (V : Set Z) = Set.univ := by
      simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using V.property
    exact ⟨genericPoint _, hV ▸ Set.mem_univ _⟩)
  have hcomp : pullback.snd p i ≫ i ≫ s = pullback.fst p i ≫ p ≫ s := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  rw [Stacks.Chow.schemeDeltaDimension_congr C hcomp,
    Stacks.Chow.schemeDeltaDimension_eq_genericPoint,
    Stacks.Chow.relativeDimension_comp_closedImmersion, hZ] at hW
  have hsub : Chow.subvarietyClass i = ofChowGroup C s k
      (QuotientAddGroup.mk' _ (Stacks.Chow.cycleAssociatedToClosedSubscheme C s i k)) := by
    rw [ofChowGroup_mk, Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C s i k rfl,
      Chow.subvarietyClass]
  refine ⟨hint, ?_⟩
  rw [hsub, pullTotal, totalMap_ofChowGroup, Stacks.Chow.bundlePullback_mk, ofChowGroup_mk,
    Stacks.Chow.flatPullback_cycleAssociatedToClosedSubscheme C (p ≫ s) s p rfl n hd k i hZ,
    Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single C (p ≫ s) (pullback.fst p i) _
      (WithBotTop.coe_injective hW)]
  rfl

end TasepSchubert.Bridge
