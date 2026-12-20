/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FormulaOfRank
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.OverQuotients
public import StacksFrontier.AlgebraicGeometry.FlagTower.Tower
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeReflexive
public import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleCohomology.TopRowPullback
public import StacksFrontier.AlgebraicGeometry.StalkFiniteType.Basic
public import TasepSchubert.Defs.FultonInputs

/-!
# The projective bundle of lines from the Stacks projective bundle

The Stacks library proves that `bundle G` represents invertible quotients of pullbacks of `G`.
Applied to the dual of `E`, and dualized, this gives the bundle of lines in `E`, using the
comparison between duality and pullback.

## Main definitions

* `lineIncl`: The tautological line subbundle on the projective bundle of the dual of `E`.

## Main results

* `isProjectiveBundleOfLines_lineIncl`: The projective bundle of the dual of `E` is the bundle
  of lines in `E`.
* `projectiveLinesInput`: The projective bundle of lines exists, and it is proper and flat.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.Chow (bundle bundleProj bundleTwist bundleTautological pullbackDualMap)

universe u

/-- Finite local freeness in the Stacks library. -/
abbrev FinLocFree {X : Scheme.{u}} (E : X.Modules) : Prop :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E

/-- Finite local freeness of a given rank in the Stacks library. -/
abbrev FinLocFreeOfRank {X : Scheme.{u}} (E : X.Modules) (r : ℕ) : Prop :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf) E r

/-- The rank predicates have the same definition. -/
theorem hasRank_iff {X : Scheme.{u}} (E : X.Modules) (r : ℕ) :
    Chow.HasRank E r ↔ FinLocFreeOfRank E r :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_isFiniteLocallyFreeOfRankData⟩

/-- A sheaf of modules is a vector bundle exactly when it is finite locally free. -/
theorem isVectorBundle_iff {X : Scheme.{u}} (E : X.Modules) :
    Chow.IsVectorBundle E ↔ FinLocFree E := by
  constructor
  · rintro ⟨h, h'⟩
    have : _root_.SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) E := h
    have : E.IsFiniteType := h'
    exact Stacks.StalkFiniteType.isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType E
  · intro h
    obtain ⟨q, hq, hq'⟩ := h.exists_isFiniteLocallyFreeData
    exact ⟨⟨q, hq⟩, ⟨q, hq'⟩⟩

/-- A finite locally free sheaf of rank `r` is finite locally free. -/
theorem finLocFree_of_rank {X : Scheme.{u}} {E : X.Modules} {r : ℕ} (h : FinLocFreeOfRank E r) :
    FinLocFree E :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E r

section Duality

variable {X : Scheme.{u}}

/-- A line subbundle gives an epimorphism on duals. -/
theorem epi_dualMap_of_isLineSubbundle {M F : X.Modules} [hF : FinLocFree F] {j : M ⟶ F}
    (hj : Chow.IsLineSubbundle j) : Epi (dualMap j) := by
  obtain ⟨hmono, hrank, hcok⟩ := hj
  have hM : FinLocFree M := finLocFree_of_rank ((hasRank_iff M 1).mp hrank)
  have hC : FinLocFree (cokernel j) := (isVectorBundle_iff _).mp hcok
  exact epi_dualMap_of_shortExact j (cokernel.π j) (cokernel.condition j) hmono inferInstance
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j))
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree M)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree F)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree _)

/-- Two line subbundles agree exactly when the dual quotients agree. -/
theorem exists_iso_iff_dualMap {M M' F : X.Modules} [FinLocFree F] [FinLocFree M] [FinLocFree M']
    (j : M ⟶ F) (j' : M' ⟶ F) :
    (∃ e : M ≅ M', e.hom ≫ j' = j) ↔
      ∃ φ : dualSheaf M' ≅ dualSheaf M, dualMap j' ≫ φ.hom = dualMap j := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨dualSheafIsoOfIso e, (dualMap_comp _ _).symm⟩
  · rintro ⟨φ, hφ⟩
    have := isIso_toDoubleDual_of_isFiniteLocallyFree F
    have := isIso_toDoubleDual_of_isFiniteLocallyFree M
    have := isIso_toDoubleDual_of_isFiniteLocallyFree M'
    refine ⟨asIso (toDoubleDual M) ≪≫ dualSheafIsoOfIso φ ≪≫
      (asIso (toDoubleDual M')).symm, ?_⟩
    rw [← cancel_mono (toDoubleDual F)]
    have h1 := toDoubleDual_naturality j
    have h2 := toDoubleDual_naturality j'
    have h3 : inv (toDoubleDual M') ≫ j' ≫ toDoubleDual F = doubleDualMap j' := by
      rw [h2, IsIso.inv_hom_id_assoc]
    have h4 : dualMap φ.hom ≫ doubleDualMap j' = doubleDualMap j := by
      rw [doubleDualMap, ← dualMap_comp, hφ, doubleDualMap]
    change ((toDoubleDual M ≫ dualMap φ.hom ≫ inv (toDoubleDual M')) ≫ j') ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, h3, h4, ← h1]

end Duality

/-! ### Duality and pullback -/

/-- The dual base-change map, with Mathlib's pullback functor in its type. -/
noncomputable def pdm {T S : Scheme.{u}} (f : T ⟶ S) (N : S.Modules) :
    (Scheme.Modules.pullback f).obj (dualSheaf N) ⟶
      dualSheaf ((Scheme.Modules.pullback f).obj N) :=
  pullbackDualMap f N

/-- For `N` finite locally free, the dual base-change map `pdm f N` is an isomorphism. -/
theorem isIso_pdm {T S : Scheme.{u}} (f : T ⟶ S) (N : S.Modules) [hN : FinLocFree N] :
    IsIso (pdm f N) :=
  Stacks.Chow.pullbackDualMap_isIso f N hN

/-- The dual base-change map `pdm f` is natural in the sheaf of modules. -/
theorem pdm_naturality {T S : Scheme.{u}} (f : T ⟶ S) {M N : S.Modules} (c : M ⟶ N) :
    (Scheme.Modules.pullback f).map (dualMap c) ≫ pdm f M =
      pdm f N ≫ dualMap ((Scheme.Modules.pullback f).map c) :=
  Stacks.AlgebraicGeometry.ProjectiveBundleCohomology.pullbackDualMap_naturality f c

/-- The dual base-change map along `g ≫ p` is the composite of those along `p` and `g`,
up to the comparison isomorphisms `Scheme.Modules.pullbackComp g p`. -/
theorem pdm_comp {T P S : Scheme.{u}} (g : T ⟶ P) (p : P ⟶ S) (N : S.Modules) :
    (Scheme.Modules.pullbackComp g p).hom.app (dualSheaf N) ≫ pdm (g ≫ p) N ≫
        dualMap ((Scheme.Modules.pullbackComp g p).hom.app N) =
      (Scheme.Modules.pullback g).map (pdm p N) ≫ pdm g ((Scheme.Modules.pullback p).obj N) :=
  Stacks.Chow.pullbackDualMap_comp g p N

/-- The pullback of a finite locally free sheaf is finite locally free. -/
theorem finLocFree_pullback {T S : Scheme.{u}} (f : T ⟶ S) (N : S.Modules) [hN : FinLocFree N] :
    FinLocFree ((Scheme.Modules.pullback f).obj N) :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f N hN

/-- A pulled back finite locally free sheaf is the dual of the pullback of its dual. -/
noncomputable def dualPullbackIso {T S : Scheme.{u}} (f : T ⟶ S) (E : S.Modules)
    [FinLocFree E] :
    (Scheme.Modules.pullback f).obj E ≅
      dualSheaf ((Scheme.Modules.pullback f).obj (dualSheaf E)) :=
  haveI := finLocFree_pullback f E
  haveI := isIso_toDoubleDual_of_isFiniteLocallyFree ((Scheme.Modules.pullback f).obj E)
  haveI := isIso_pdm f E
  asIso (toDoubleDual ((Scheme.Modules.pullback f).obj E)) ≪≫
    dualSheafIsoOfIso (asIso (pdm f E))

/-- The forward map of `dualPullbackIso f E` is the double-dual map followed by the dual of
`pdm f E`. -/
theorem dualPullbackIso_hom {T S : Scheme.{u}} (f : T ⟶ S) (E : S.Modules) [FinLocFree E] :
    (dualPullbackIso f E).hom =
      toDoubleDual ((Scheme.Modules.pullback f).obj E) ≫ dualMap (pdm f E) :=
  rfl

/-- The dual base-change map followed by the dual of the inverse of `dualPullbackIso f E` is the
double-dual map of the pullback of the dual of `E`. -/
theorem pdm_dualMap_dualPullbackIso_inv {T S : Scheme.{u}} (f : T ⟶ S) (E : S.Modules)
    [FinLocFree E] :
    pdm f E ≫ dualMap (dualPullbackIso f E).inv =
      toDoubleDual ((Scheme.Modules.pullback f).obj (dualSheaf E)) := by
  have h : toDoubleDual ((Scheme.Modules.pullback f).obj (dualSheaf E)) ≫
      dualMap (dualPullbackIso f E).hom = pdm f E := by
    rw [dualPullbackIso_hom, dualMap_comp]
    have h1 := toDoubleDual_naturality (pdm f E)
    rw [doubleDualMap] at h1
    rw [← Category.assoc, ← h1, Category.assoc, toDoubleDual_dualMap_comp, Category.comp_id]
  calc pdm f E ≫ dualMap (dualPullbackIso f E).inv
      = (toDoubleDual _ ≫ dualMap (dualPullbackIso f E).hom) ≫
          dualMap (dualPullbackIso f E).inv := by rw [h]
    _ = toDoubleDual _ := by
      rw [Category.assoc, ← dualMap_comp, Iso.inv_hom_id, dualMap_id, Category.comp_id]

/-! ### The tautological line -/

section Bundle

variable {S : Scheme.{u}} (E : S.Modules) [FinLocFree E] [FinLocFree (dualSheaf E)]

/-- The tautological line subbundle on the projective bundle of the dual. -/
noncomputable def lineIncl :
    dualSheaf (bundleTwist (dualSheaf E)) ⟶
      (Scheme.Modules.pullback (bundleProj (dualSheaf E))).obj E :=
  dualMap (bundleTautological (dualSheaf E)) ≫ (dualPullbackIso (bundleProj (dualSheaf E)) E).inv

/-- The quotient dual to `lineIncl E` is the tautological quotient, followed by the double-dual
map of the twisting sheaf. -/
theorem pdm_dualMap_lineIncl :
    pdm (bundleProj (dualSheaf E)) E ≫ dualMap (lineIncl E) =
      bundleTautological (dualSheaf E) ≫ toDoubleDual (bundleTwist (dualSheaf E)) := by
  rw [lineIncl, dualMap_comp, ← Category.assoc, pdm_dualMap_dualPullbackIso_inv,
    toDoubleDual_naturality, doubleDualMap]

/-- The line pulled back along a morphism to the projective bundle, included in the pullback of
`E` to the source. -/
noncomputable def lineAlong {T : Scheme.{u}} {f : T ⟶ S} (g : T ⟶ bundle (dualSheaf E))
    (hg : g ≫ bundleProj (dualSheaf E) = f) :
    (Scheme.Modules.pullback g).obj (dualSheaf (bundleTwist (dualSheaf E))) ⟶
      (Scheme.Modules.pullback f).obj E :=
  (Scheme.Modules.pullback g).map (lineIncl E) ≫
    (Scheme.Modules.pullbackComp g (bundleProj (dualSheaf E))).hom.app E ≫
      (Scheme.Modules.pullbackCongr hg).hom.app E

/-- The quotient dual to the pulled back line is the pulled back tautological quotient. -/
theorem pdm_dualMap_lineAlong {T : Scheme.{u}} {f : T ⟶ S} (g : T ⟶ bundle (dualSheaf E))
    (hg : g ≫ bundleProj (dualSheaf E) = f) :
    pdm f E ≫ dualMap (lineAlong E g hg) =
      (Scheme.Modules.pullbackCongr hg).inv.app (dualSheaf E) ≫
        Stacks.Modules.quotientMapAlong (bundleProj (dualSheaf E))
          (bundleTautological (dualSheaf E)) g ≫
        (Scheme.Modules.pullback g).map (toDoubleDual (bundleTwist (dualSheaf E))) ≫
          pdm g (dualSheaf (bundleTwist (dualSheaf E))) := by
  subst hg
  have hiso : IsIso ((Scheme.Modules.pullbackComp g (bundleProj (dualSheaf E))).hom.app
      (dualSheaf E)) := NatIso.hom_app_isIso _ _
  have hepi : Epi ((Scheme.Modules.pullbackComp g (bundleProj (dualSheaf E))).hom.app
      (dualSheaf E)) := IsIso.epi_of_iso _
  rw [← cancel_epi
    ((Scheme.Modules.pullbackComp g (bundleProj (dualSheaf E))).hom.app (dualSheaf E))]
  have hc (N : S.Modules) : (Scheme.Modules.pullbackCongr
      (rfl : g ≫ bundleProj (dualSheaf E) =
        g ≫ bundleProj (dualSheaf E))).hom.app N = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  have hc' (N : S.Modules) : (Scheme.Modules.pullbackCongr
      (rfl : g ≫ bundleProj (dualSheaf E) =
        g ≫ bundleProj (dualSheaf E))).inv.app N = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [hc', Category.id_comp, lineAlong, hc, Category.comp_id, dualMap_comp,
    ← Category.assoc (pdm _ E), ← Category.assoc, pdm_comp, Category.assoc, ← pdm_naturality,
    ← Category.assoc, ← Functor.map_comp, pdm_dualMap_lineIncl, Functor.map_comp,
    Stacks.Modules.quotientMapAlong]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The tautological line `lineIncl E` is a line subbundle of the pullback of `E`. -/
theorem isLineSubbundle_lineIncl : Chow.IsLineSubbundle (lineIncl E) := by
  have hL : FinLocFreeOfRank (bundleTwist (dualSheaf E)) 1 :=
    Stacks.Chow.isFiniteLocallyFreeOfRank_bundleTwist (dualSheaf E)
  have hL' := finLocFree_of_rank hL
  have hF := finLocFree_pullback (bundleProj (dualSheaf E)) (dualSheaf E)
  have hepi := Stacks.Chow.epi_bundleTautological (dualSheaf E)
  have hK := Stacks.FlagTower.isFiniteLocallyFree_kernel_bundleTautological (dualSheaf E)
  set q := bundleTautological (dualSheaf E)
  obtain ⟨w', hS⟩ := exists_dualSheaf_shortExact (kernel.ι q) q
    (kernel.condition q) inferInstance
    hepi (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q))
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree (hM := hK) _)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree (hM := hF) _)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree (hM := hL') _)
  have hmono : Mono (dualMap q) := hS.mono_f
  refine ⟨?_, (hasRank_iff _ 1).mpr (isFiniteLocallyFreeOfRank_dualSheaf _ 1 hL), ?_⟩
  · unfold lineIncl
    infer_instance
  · refine (isVectorBundle_iff _).mpr ?_
    have e1 : cokernel (lineIncl E) ≅ cokernel (dualMap q) := cokernelCompIsIso _ _
    have e2 : cokernel (dualMap q) ≅ dualSheaf (kernel q) :=
      Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hS
    have hKd : FinLocFree (dualSheaf (kernel q)) := isFiniteLocallyFree_dualSheaf _ hK
    exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
      (e1 ≪≫ e2).symm (h := hKd)

/-- The Stacks projective bundle of the dual is the bundle of lines. -/
theorem isProjectiveBundleOfLines_lineIncl :
    Chow.IsProjectiveBundleOfLines (bundleProj (dualSheaf E)) E (lineIncl E) := by
  refine ⟨(isVectorBundle_iff E).mpr inferInstance, isLineSubbundle_lineIncl E, ?_⟩
  intro T f M j hj
  have hMr : FinLocFreeOfRank M 1 := (hasRank_iff M 1).mp hj.2.1
  have hM := finLocFree_of_rank hMr
  have hF := finLocFree_pullback f E
  have := isIso_pdm f E
  have hepi : Epi (pdm f E) := IsIso.epi_of_iso _
  have hepi' := epi_dualMap_of_isLineSubbundle hj
  let Q : Stacks.Divisors.InvertibleQuotient T
      ((Scheme.Modules.pullback f).obj (dualSheaf E)) :=
    { L := dualSheaf M
      invertible :=
        (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one T _).mpr
          (isFiniteLocallyFreeOfRank_dualSheaf M 1 hMr)
      q := pdm f E ≫ dualMap j
      epi := epi_comp _ _ }
  have hLr : FinLocFreeOfRank (dualSheaf (bundleTwist (dualSheaf E))) 1 :=
    isFiniteLocallyFreeOfRank_dualSheaf _ 1
      (Stacks.Chow.isFiniteLocallyFreeOfRank_bundleTwist (dualSheaf E))
  have hL := finLocFree_of_rank hLr
  have hO := finLocFree_of_rank (Stacks.Chow.isFiniteLocallyFreeOfRank_bundleTwist (dualSheaf E))
  have key (g : T ⟶ bundle (dualSheaf E)) (hg : g ≫ bundleProj (dualSheaf E) = f) :
      Stacks.Chow.bundleOverEquiv (dualSheaf E) f ⟨g, hg⟩ = Quotient.mk _ Q ↔
        ∃ e : M ≅ (Scheme.Modules.pullback g).obj (dualSheaf (bundleTwist (dualSheaf E))),
          e.hom ≫ lineAlong E g hg = j := by
    have := finLocFree_pullback g (dualSheaf (bundleTwist (dualSheaf E)))
    have := isIso_pdm g (dualSheaf (bundleTwist (dualSheaf E)))
    have := isIso_toDoubleDual_of_isFiniteLocallyFree (bundleTwist (dualSheaf E))
    let β := (Scheme.Modules.pullback g).mapIso (asIso (toDoubleDual (bundleTwist (dualSheaf E))))
      ≪≫ asIso (pdm g (dualSheaf (bundleTwist (dualSheaf E))))
    have hβ := pdm_dualMap_lineAlong E g hg
    rw [Stacks.Chow.bundleOverEquiv_eq_iff, exists_iso_iff_dualMap]
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨β.symm ≪≫ α, ?_⟩
      rw [← cancel_epi (pdm f E), ← Category.assoc, hβ]
      refine Eq.trans ?_ hα
      change (_ ≫ _ ≫ β.hom) ≫ β.inv ≫ α.hom = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · rintro ⟨φ, hφ⟩
      refine ⟨β ≪≫ φ, ?_⟩
      change _ ≫ _ ≫ β.hom ≫ φ.hom = pdm f E ≫ dualMap j
      rw [← hφ, ← Category.assoc (pdm f E), hβ]
      change _ = (_ ≫ _ ≫ β.hom) ≫ φ.hom
      simp only [Category.assoc]
  let g₀ := (Stacks.Chow.bundleOverEquiv (dualSheaf E) f).symm (Quotient.mk _ Q)
  refine ⟨g₀.val, ⟨g₀.property, (key g₀.val g₀.property).mp (Equiv.apply_symm_apply _ _)⟩, ?_⟩
  rintro g ⟨hg, e, he⟩
  exact congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr ((key g hg).mpr ⟨e, he⟩))

end Bundle

/-- Fulton, §3.1: the projective bundle of lines exists, and it is proper and flat. -/
theorem projectiveLinesInput : ProjectiveLinesInput := by
  intro S _ E r hr hE
  have hE' : FinLocFreeOfRank E r := (hasRank_iff E r).mp hE
  have hEf := finLocFree_of_rank hE'
  have hG : FinLocFreeOfRank (dualSheaf E) r := isFiniteLocallyFreeOfRank_dualSheaf E r hE'
  have hGf := finLocFree_of_rank hG
  have hflat : Flat (bundleProj (dualSheaf E)) := Stacks.Chow.flat_bundleProj_ofRank (dualSheaf E) r
  have : IsLocallyNoetherian (bundle (dualSheaf E)) :=
    LocallyOfFiniteType.isLocallyNoetherian (bundleProj (dualSheaf E))
  have : CompactSpace (bundle (dualSheaf E)) :=
    QuasiCompact.compactSpace_of_compactSpace (bundleProj (dualSheaf E))
  exact ⟨bundle (dualSheaf E), { }, bundleProj (dualSheaf E), _, lineIncl E,
    isProjectiveBundleOfLines_lineIncl E, inferInstance, hflat⟩

end TasepSchubert.Bridge
