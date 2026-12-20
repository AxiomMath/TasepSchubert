/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Constructions.VectorBundlePoints
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.GenericStalkRankOne
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PullbackUnitBaseChange
public import StacksFrontier.AlgebraicGeometry.ReflexiveHull.UnitDual
public import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Defs.EquivariantInputs

/-!
# The total space of a vector bundle

The scheme representing sections of `E` is the Stacks vector bundle of the dual of `E`.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.FundamentalGroup Stacks.Algebraization

universe u

variable {X : Scheme.{u}}

/-- The trivial line bundle on `X`: the free module on one generator. -/
noncomputable abbrev trivialLine (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.free (ULift.{u} Unit)

/-- The trivial line is the structure sheaf. -/
noncomputable def trivialLineIso (X : Scheme.{u}) :
    trivialLine X ≅ SheafOfModules.unit X.ringCatSheaf :=
  coproductUniqueIso fun _ : ULift.{u} Unit => SheafOfModules.unit X.ringCatSheaf

/-- The dual of the trivial line is the structure sheaf. -/
noncomputable def dualTrivialLineIso (X : Scheme.{u}) :
    dualSheaf (trivialLine X) ≅ SheafOfModules.unit X.ringCatSheaf :=
  dualSheafIsoOfIso (trivialLineIso X).symm ≪≫ unitDualIso X

/-- The trivial line is finite locally free. -/
theorem finLocFree_trivialLine (X : Scheme.{u}) : FinLocFree (trivialLine X) :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
    (trivialLineIso X).symm
    (h := finLocFree_of_rank
      ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ 1).mp
        (Scheme.Modules.isFiniteLocallyFreeOfRank_one_unit X)))

/-- Dualizing morphisms `M ⟶ N` is injective when `N` is finite locally free. -/
theorem dualMap_injective {M N : X.Modules} [FinLocFree N] :
    Function.Injective (dualMap : (M ⟶ N) → (dualSheaf N ⟶ dualSheaf M)) := by
  intro t t' h
  have := isIso_toDoubleDual_of_isFiniteLocallyFree N
  have hm : Mono (toDoubleDual N) := IsIso.mono_of_iso _
  rw [← cancel_mono (toDoubleDual N), toDoubleDual_naturality, toDoubleDual_naturality,
    doubleDualMap, doubleDualMap, h]

/-- Dualizing morphisms `M ⟶ N` is bijective when `M` and `N` are finite locally free. -/
theorem dualMap_bijective {M N : X.Modules} [hM : FinLocFree M] [hN : FinLocFree N] :
    Function.Bijective (dualMap : (M ⟶ N) → (dualSheaf N ⟶ dualSheaf M)) := by
  refine ⟨dualMap_injective, fun φ => ?_⟩
  have := isIso_toDoubleDual_of_isFiniteLocallyFree N
  have := isIso_toDoubleDual_of_isFiniteLocallyFree M
  have hMd : FinLocFree (dualSheaf M) := isFiniteLocallyFree_dualSheaf M hM
  let t : M ⟶ N := toDoubleDual M ≫ dualMap φ ≫ inv (toDoubleDual N)
  refine ⟨t, dualMap_injective ?_⟩
  have h : toDoubleDual M ≫ doubleDualMap t = toDoubleDual M ≫ dualMap φ := by
    rw [← toDoubleDual_naturality]
    change (toDoubleDual M ≫ dualMap φ ≫ inv (toDoubleDual N)) ≫ toDoubleDual N = _
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have he : Epi (toDoubleDual M) := IsIso.epi_of_iso _
  exact (cancel_epi (toDoubleDual M)).mp h

section Classify

variable (E : X.Modules) [FinLocFree E]

/-- A section of the pullback of `E`, seen as a functional on the pullback of the dual. -/
noncomputable def dualHom {T : Scheme.{u}} (f : T ⟶ X)
    (t : (Scheme.Modules.pullback f).obj (trivialLine X) ⟶ (Scheme.Modules.pullback f).obj E) :
    (Scheme.Modules.pullback f).obj (dualSheaf E) ⟶
      (Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  haveI := finLocFree_trivialLine X
  haveI := isIso_pdm f (trivialLine X)
  pdm f E ≫ dualMap t ≫ inv (pdm f (trivialLine X)) ≫
    (Scheme.Modules.pullback f).map (dualTrivialLineIso X).hom

/-- The map `dualHom E f` is bijective. -/
theorem dualHom_bijective {T : Scheme.{u}} (f : T ⟶ X) : Function.Bijective (dualHom E f) := by
  have := finLocFree_trivialLine X
  have := isIso_pdm f (trivialLine X)
  have := isIso_pdm f E
  have := finLocFree_pullback f E
  have := finLocFree_pullback f (trivialLine X)
  let α := asIso (pdm f E)
  let β := (asIso (pdm f (trivialLine X))).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (dualTrivialLineIso X)
  have h : dualHom E f = (α.symm.homCongr β) ∘ dualMap := by
    funext t
    rfl
  rw [h]
  exact (Equiv.bijective _).comp dualMap_bijective

/-- For the factorization `h ≫ g = h ≫ g` by `rfl`, the forward map of `pullbackObjFactorIso` is
the component of `Scheme.Modules.pullbackComp h g`. -/
theorem factorIso_rfl_hom {Z Z' S : Scheme.{u}} (g : Z ⟶ S) (h : Z' ⟶ Z) (M : S.Modules) :
    (pullbackObjFactorIso M h (rfl : h ≫ g = h ≫ g)).hom =
      (Scheme.Modules.pullbackComp h g).hom.app M := by
  simp [pullbackObjFactorIso, pullbackFactorIso, Scheme.Modules.pullbackCongr]

/-- For the factorization `h ≫ g = h ≫ g` by `rfl`, `pullbackObjFactorIso` is the component of
`Scheme.Modules.pullbackComp h g`. -/
theorem factorIso_rfl {Z Z' S : Scheme.{u}} (g : Z ⟶ S) (h : Z' ⟶ Z) (M : S.Modules) :
    pullbackObjFactorIso M h (rfl : h ≫ g = h ≫ g) =
      (Scheme.Modules.pullbackComp h g).app M :=
  Iso.ext (factorIso_rfl_hom g h M)

/-- For the factorization `h ≫ g = h ≫ g` by `rfl`, `pullbackHomMap` pulls `v` back along `h`
and conjugates by the components of `Scheme.Modules.pullbackComp h g`. -/
theorem pullbackHomMap_rfl {Z Z' S : Scheme.{u}} (g : Z ⟶ S) (h : Z' ⟶ Z) (A B : S.Modules)
    (v : (Scheme.Modules.pullback g).obj A ⟶ (Scheme.Modules.pullback g).obj B) :
    pullbackHomMap A B h (rfl : h ≫ g = h ≫ g) v =
      ((Scheme.Modules.pullbackComp h g).app A).inv ≫ (Scheme.Modules.pullback h).map v ≫
        ((Scheme.Modules.pullbackComp h g).app B).hom := by
  rw [pullbackHomMap, factorIso_rfl, factorIso_rfl]

/-- `pullbackHomMap A B g h v = t` exactly when the pullback of `v` along `g` agrees with `t`
after composing with the isomorphisms `Scheme.Modules.pullbackComp g p` and
`Scheme.Modules.pullbackCongr h`. -/
theorem pullbackHomMap_eq_iff {T V : Scheme.{u}} {f : T ⟶ X} {p : V ⟶ X} (g : T ⟶ V)
    (h : g ≫ p = f) (A B : X.Modules)
    (v : (Scheme.Modules.pullback p).obj A ⟶ (Scheme.Modules.pullback p).obj B)
    (t : (Scheme.Modules.pullback f).obj A ⟶ (Scheme.Modules.pullback f).obj B) :
    pullbackHomMap A B g h v = t ↔
      (Scheme.Modules.pullback g).map v ≫ (Scheme.Modules.pullbackComp g p).hom.app B ≫
          (Scheme.Modules.pullbackCongr h).hom.app B =
        (Scheme.Modules.pullbackComp g p).hom.app A ≫
          (Scheme.Modules.pullbackCongr h).hom.app A ≫ t := by
  subst h
  have hc (N : X.Modules) :
      (Scheme.Modules.pullbackCongr (rfl : g ≫ p = g ≫ p)).hom.app N = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [hc, hc, Category.comp_id, Category.id_comp, pullbackHomMap, factorIso_rfl, factorIso_rfl,
    Iso.inv_comp_eq]
  rfl

omit [FinLocFree E] in
/-- Duality commutes with further pullback. -/
theorem dualHom_pullbackHomMap {T V : Scheme.{u}} {f : T ⟶ X} {p : V ⟶ X} (g : T ⟶ V)
    (h : g ≫ p = f)
    (v : (Scheme.Modules.pullback p).obj (trivialLine X) ⟶ (Scheme.Modules.pullback p).obj E) :
    dualHom E f (pullbackHomMap _ _ g h v) = pullbackHomMap _ _ g h (dualHom E p v) := by
  subst h
  have := finLocFree_trivialLine X
  have h1 := isIso_pdm p (trivialLine X)
  have h2 := isIso_pdm (g ≫ p) (trivialLine X)
  let c (N : X.Modules) := (Scheme.Modules.pullbackComp g p).app N
  have hE : (c (dualSheaf E)).hom ≫ pdm (g ≫ p) E ≫ dualMap (c E).hom =
      (Scheme.Modules.pullback g).map (pdm p E) ≫ pdm g ((Scheme.Modules.pullback p).obj E) :=
    pdm_comp g p E
  have hO : (c (dualSheaf (trivialLine X))).hom ≫ pdm (g ≫ p) (trivialLine X) ≫
        dualMap (c (trivialLine X)).hom =
      (Scheme.Modules.pullback g).map (pdm p (trivialLine X)) ≫
        pdm g ((Scheme.Modules.pullback p).obj (trivialLine X)) :=
    pdm_comp g p (trivialLine X)
  have hO' : pdm g ((Scheme.Modules.pullback p).obj (trivialLine X)) ≫
        dualMap (c (trivialLine X)).inv ≫ inv (pdm (g ≫ p) (trivialLine X)) =
      (Scheme.Modules.pullback g).map (inv (pdm p (trivialLine X))) ≫
        (c (dualSheaf (trivialLine X))).hom := by
    have hm : Mono (pdm (g ≫ p) (trivialLine X) ≫ dualMap (c (trivialLine X)).hom) :=
      haveI : IsIso (dualMap (c (trivialLine X)).hom) :=
        (dualSheafIsoOfIso (c (trivialLine X))).isIso_hom
      haveI := h2
      haveI : IsIso (pdm (g ≫ p) (trivialLine X) ≫ dualMap (c (trivialLine X)).hom) :=
        IsIso.comp_isIso
      IsIso.mono_of_iso _
    rw [← cancel_mono (pdm (g ≫ p) (trivialLine X) ≫ dualMap (c (trivialLine X)).hom)]
    have e1 : dualMap (c (trivialLine X)).inv ≫ dualMap (c (trivialLine X)).hom = 𝟙 _ := by
      rw [← dualMap_comp, Iso.hom_inv_id, dualMap_id]
    have e2 : (Scheme.Modules.pullback g).map (inv (pdm p (trivialLine X))) ≫
        (Scheme.Modules.pullback g).map (pdm p (trivialLine X)) = 𝟙 _ := by
      rw [← Functor.map_comp, IsIso.inv_hom_id]
      exact CategoryTheory.Functor.map_id _ _
    calc _ = pdm g ((Scheme.Modules.pullback p).obj (trivialLine X)) ≫
          dualMap (c (trivialLine X)).inv ≫ dualMap (c (trivialLine X)).hom := by
            simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = pdm g ((Scheme.Modules.pullback p).obj (trivialLine X)) := by
            rw [e1]
            exact Category.comp_id _
      _ = ((Scheme.Modules.pullback g).map (inv (pdm p (trivialLine X))) ≫
          (Scheme.Modules.pullback g).map (pdm p (trivialLine X))) ≫
            pdm g ((Scheme.Modules.pullback p).obj (trivialLine X)) := by
            rw [e2, Category.id_comp]
      _ = _ := by rw [Category.assoc, ← hO, Category.assoc]
  have hv := pdm_naturality g v
  have hδ : (c (dualSheaf (trivialLine X))).hom ≫
        (Scheme.Modules.pullback (g ≫ p)).map (dualTrivialLineIso X).hom =
      (Scheme.Modules.pullback g).map
        ((Scheme.Modules.pullback p).map (dualTrivialLineIso X).hom) ≫
          (c (SheafOfModules.unit X.ringCatSheaf)).hom :=
    ((Scheme.Modules.pullbackComp g p).hom.naturality (dualTrivialLineIso X).hom).symm
  refine Eq.trans ?_ (pullbackHomMap_rfl p g _ _ (dualHom E p v)).symm
  rw [pullbackHomMap_rfl]
  change dualHom E (g ≫ p) ((c _).inv ≫ _ ≫ (c _).hom) = (c _).inv ≫ _ ≫ (c _).hom
  rw [Iso.eq_inv_comp]
  unfold dualHom
  rw [dualMap_comp, dualMap_comp]
  calc (c (dualSheaf E)).hom ≫ pdm (g ≫ p) E ≫ ((dualMap (c E).hom ≫
        dualMap ((Scheme.Modules.pullback g).map v)) ≫ dualMap (c (trivialLine X)).inv) ≫
        inv (pdm (g ≫ p) (trivialLine X)) ≫
          (Scheme.Modules.pullback (g ≫ p)).map (dualTrivialLineIso X).hom
      = ((c (dualSheaf E)).hom ≫ pdm (g ≫ p) E ≫ dualMap (c E).hom) ≫
          dualMap ((Scheme.Modules.pullback g).map v) ≫ (dualMap (c (trivialLine X)).inv ≫
            inv (pdm (g ≫ p) (trivialLine X))) ≫
              (Scheme.Modules.pullback (g ≫ p)).map (dualTrivialLineIso X).hom := by
        simp only [Category.assoc]
    _ = (Scheme.Modules.pullback g).map (pdm p E) ≫
          (pdm g ((Scheme.Modules.pullback p).obj E) ≫
            dualMap ((Scheme.Modules.pullback g).map v)) ≫ (dualMap (c (trivialLine X)).inv ≫
              inv (pdm (g ≫ p) (trivialLine X))) ≫
                (Scheme.Modules.pullback (g ≫ p)).map (dualTrivialLineIso X).hom := by
        rw [hE]; simp only [Category.assoc]
    _ = (Scheme.Modules.pullback g).map (pdm p E) ≫
          (Scheme.Modules.pullback g).map (dualMap v) ≫
            (pdm g ((Scheme.Modules.pullback p).obj (trivialLine X)) ≫
              dualMap (c (trivialLine X)).inv ≫ inv (pdm (g ≫ p) (trivialLine X))) ≫
                (Scheme.Modules.pullback (g ≫ p)).map (dualTrivialLineIso X).hom := by
        rw [← hv]; simp only [Category.assoc]
    _ = (Scheme.Modules.pullback g).map (pdm p E) ≫
          (Scheme.Modules.pullback g).map (dualMap v) ≫
            (Scheme.Modules.pullback g).map (inv (pdm p (trivialLine X))) ≫
              (c (dualSheaf (trivialLine X))).hom ≫
                (Scheme.Modules.pullback (g ≫ p)).map (dualTrivialLineIso X).hom := by
        rw [hO']; simp only [Category.assoc]
    _ = _ := by
        rw [hδ]; simp only [Functor.map_comp, Category.assoc]

variable [(dualSheaf E).IsQuasicoherent]

/-- The map to the Stacks vector bundle given by a section of the pullback of `E`. -/
noncomputable def classify {T : Scheme.{u}} (f : T ⟶ X)
    (t : (Scheme.Modules.pullback f).obj (trivialLine X) ⟶ (Scheme.Modules.pullback f).obj E) :
    Over.mk f ⟶ Scheme.Modules.vectorBundleOver X (F := dualSheaf E) :=
  (Scheme.Modules.vectorBundleHomEquiv (dualSheaf E) (Over.mk f)).symm
    (pushforwardHomOfPullbackHom (dualSheaf E) f (dualHom E f t))

/-- Sections of the pullback of `E` along `f` correspond bijectively to morphisms from
`Over.mk f` to the Stacks vector bundle of the dual of `E`. -/
theorem classify_bijective {T : Scheme.{u}} (f : T ⟶ X) : Function.Bijective (classify E f) :=
  (Equiv.bijective _).comp
    ((bijective_pushforwardHomOfPullbackHom (dualSheaf E) f).comp (dualHom_bijective E f))

omit [FinLocFree E] in
/-- `classify` is natural: classifying the pullback of a section along `g` is the composite of
`g` with the classifying map of the section. -/
theorem classify_pullbackHomMap {T V : Scheme.{u}} {f : T ⟶ X} {p : V ⟶ X} (g : T ⟶ V)
    (h : g ≫ p = f)
    (v : (Scheme.Modules.pullback p).obj (trivialLine X) ⟶ (Scheme.Modules.pullback p).obj E) :
    classify E f (pullbackHomMap _ _ g h v) =
      (Over.homMk g h : Over.mk f ⟶ Over.mk p) ≫ classify E p v := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  refine Eq.trans ?_ (Scheme.Modules.vectorBundleHomEquiv_comp (dualSheaf E)
    (Over.homMk g h : Over.mk f ⟶ Over.mk p) (classify E p v)).symm
  rw [dualHom_pullbackHomMap, pushforwardHomOfPullbackHom_pullbackHomMap_geom]
  have h1 : Scheme.Modules.vectorBundleHomEquiv (dualSheaf E) (Over.mk p) (classify E p v) =
      pushforwardHomOfPullbackHom (dualSheaf E) p (dualHom E p v) := Equiv.apply_symm_apply _ _
  rw [h1]
  rfl

/-- A scheme representing sections of `E` is the Stacks vector bundle of the dual of `E`. -/
theorem exists_iso_vectorBundle {V : Scheme.{u}} {p : V ⟶ X}
    (hp : Chow.IsVectorBundleProjection p E) :
    ∃ c : V ≅ Scheme.Modules.vectorBundle X (dualSheaf E),
      c.hom ≫ Scheme.Modules.vectorBundleToBase X (dualSheaf E) = p := by
  obtain ⟨v, hv⟩ := hp
  have hc : IsIso (classify E p v) := by
    rw [isIso_iff_yoneda_map_bijective]
    intro Y
    constructor
    · intro a b hab
      obtain ⟨g, -, hg⟩ := hv Y.left Y.hom (pullbackHomMap _ _ a.left (Over.w a) v)
      have hb : pullbackHomMap (trivialLine X) E b.left (Over.w b) v =
          pullbackHomMap (trivialLine X) E a.left (Over.w a) v := by
        apply (classify_bijective E Y.hom).1
        rw [classify_pullbackHomMap, classify_pullbackHomMap]
        exact hab.symm
      exact Over.OverMorphism.ext
        ((hg _ ⟨Over.w a, (pullbackHomMap_eq_iff _ _ _ _ _ _).mp rfl⟩).trans
          (hg _ ⟨Over.w b, (pullbackHomMap_eq_iff _ _ _ _ _ _).mp hb⟩).symm)
    · intro w
      obtain ⟨t, ht⟩ := (classify_bijective E Y.hom).2 w
      obtain ⟨g, ⟨h, hg⟩, -⟩ := hv Y.left Y.hom t
      refine ⟨Over.homMk g h, ?_⟩
      have := classify_pullbackHomMap E g h v
      rw [(pullbackHomMap_eq_iff _ _ _ _ _ _).mpr hg] at this
      exact this.symm.trans ht
  exact ⟨(Over.forget X).mapIso (asIso (classify E p v)), Over.w (classify E p v)⟩

end Classify

end TasepSchubert.Bridge
