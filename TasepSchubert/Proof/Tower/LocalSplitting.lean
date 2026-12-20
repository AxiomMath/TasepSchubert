/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Module

/-! # Local splitting onto vector bundles -/

public section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Limits Opposite SheafOfModules TopologicalSpace

universe u

private theorem exists_local_lift {X : Scheme.{u}}
    {E F : SheafOfModules.{u} X.ringCatSheaf} (p : E ⟶ F) [Epi p]
    (U : X.Opens) (t : F.val.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (i : V ⟶ U) (s : E.val.obj (op V)),
      x ∈ V ∧ p.val.app (op V) s = F.val.map i.op t := by
  let R := X.ringCatSheaf
  -- The forgetful functor preserves pushouts: this can be checked after sheafification.
  have : PreservesColimitsOfShape WalkingSpan (toSheaf.{u} R) := by
    apply ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).preservesColimitsOfShape_iff
      (toSheaf.{u} R) WalkingSpan).mpr
    exact preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  have : (toSheaf.{u} R).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have : Epi ((toSheaf.{u} R).map p) := Functor.map_epi _ p
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi ((toSheaf.{u} R).map p)).mpr inferInstance
  obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp h U t x hx
  exact ⟨V, homOfLE hVU, s, hxV, hs⟩

private theorem finite_of_epi_free {X : Scheme.{u}} (x : X) {I J : Type u} [Finite J]
    (p : free (R := X.ringCatSheaf) J ⟶ free I) [hp : Epi p] : Finite I := by
  -- Pulling back to the residue field turns the epimorphism into a surjection of free modules.
  let K := X.residueField x
  let f := X.fromSpecResidueField x
  have : (pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward f).IsRightAdjoint)
  let P := Scheme.Modules.pullback f
  have : Epi (P.map p) := @Functor.map_epi _ _ _ _ P (by dsimp [P]; infer_instance) _ _ p hp
  let e (L : Type u) : P.obj (free (R := X.ringCatSheaf) L) ≅
      (tilde.functor K).obj (ModuleCat.of K (L →₀ K)) :=
    pullbackObjFreeIso f.toRingCatSheafHom L ≪≫ (tildeFinsupp (R := K) L).symm
  let q := (e J).inv ≫ P.map p ≫ (e I).hom
  have : Epi q := by dsimp only [q]; infer_instance
  let d := (tilde.functor K).preimage q
  have : Epi ((tilde.functor K).map d) := by
    change Epi ((tilde.functor K).map ((tilde.functor K).preimage q))
    rw [Functor.map_preimage]
    exact ‹Epi q›
  have : Epi d := (tilde.functor K).epi_of_epi_map ‹Epi ((tilde.functor K).map d)›
  have : Module.Finite K (I →₀ K) :=
    Module.Finite.of_surjective d.hom ((ModuleCat.epi_iff_surjective d).mp ‹Epi d›)
  exact (Module.finite_finsupp_self_iff.mp this).resolve_left (not_subsingleton K)

private theorem mem_cover {X : Scheme.{u}} {ι : Type*} {U : ι → X.Opens}
    (h : (Opens.grothendieckTopology X).CoversTop U) (x : X) : ∃ i, x ∈ U i := by
  apply Opens.mem_iSup.mp
  have hc : IsOpenCover U := (Opens.coversTop_iff X U).mp h
  rw [hc.iSup_eq_top]
  trivial

private theorem exists_finite_trivialization {X : Scheme.{u}}
    {F : SheafOfModules.{u} X.ringCatSheaf}
    (hF : IsVectorBundle F) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (I : Type u) (_ : Finite I),
      Nonempty (free (R := X.ringCatSheaf.over U) I ≅ F.over U) := by
  let R := X.ringCatSheaf
  have := hF.1
  have := hF.2
  obtain ⟨q, hq⟩ := IsLocallyFree.exists_isLocallyFreeData (M := F)
  obtain ⟨r, hr⟩ := IsFiniteType.exists_localGeneratorsData F
  obtain ⟨i, hi⟩ := mem_cover q.coversTop x
  obtain ⟨j, hj⟩ := mem_cover r.coversTop x
  -- Refine the free chart by a chart with finitely many generators.
  let U := q.X i ⊓ r.X j
  let iq : U ⟶ q.X i := homOfLE inf_le_left
  let ir : U ⟶ r.X j := homOfLE inf_le_right
  let G := (q.generators i).map (overMap R iq) (overMapUnitIso iq).symm
  let H := (r.generators j).map (overMap R ir) (overMapUnitIso ir).symm
  have : IsIso (q.generators i).π := LocalGeneratorsData.IsLocallyFreeData.isIso i
  have : IsIso G.π := by dsimp only [G]; infer_instance
  have : (r.generators j).IsFiniteType := LocalGeneratorsData.IsFiniteType.isFiniteType j
  have : Finite H.I := by dsimp only [H]; infer_instance
  let eG := asIso G.π ≪≫ (overFunctorMap R iq).app F
  let eH := H.π ≫ (overFunctorMap R ir).hom.app F
  let p := eH ≫ eG.inv
  have : Epi p := by dsimp only [p, eH]; infer_instance
  let L := U.sheafOfModulesEquivOver R
  have : L.functor.IsLeftAdjoint := L.toAdjunction.isLeftAdjoint
  let e (I : Type u) := mapFreeIso L.functor I (Opens.sheafOfModulesEquivOverUnit U R).symm
  let P := (e H.I).hom ≫ L.functor.map p ≫ (e G.I).inv
  have : Epi (L.functor.map p) := Functor.map_epi L.functor p
  have : Epi P := by dsimp only [P]; infer_instance
  have hxU : x ∈ U := ⟨hi, hj⟩
  exact ⟨U, hxU, G.I,
    @finite_of_epi_free U ⟨x, hxU⟩ G.I H.I ‹Finite H.I› P ‹Epi P›, ⟨eG⟩⟩

private noncomputable def sectionOverOfValue {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : X.Opens) (s : M.val.obj (op U)) :
    (M.over U).sections :=
  PresheafOfModules.sectionsMk (fun V => M.val.map V.unop.hom.op s) (by
    intro V W f
    change M.val.map f.unop.left.op (M.val.map V.unop.hom.op s) = M.val.map W.unop.hom.op s
    rw [← PresheafOfModules.map_comp_apply]
    rfl)

private theorem sectionsOver_ext {X : Scheme.{u}} {U : X.Opens}
    {M : SheafOfModules.{u} (X.ringCatSheaf.over U)} {s t : M.sections}
    (h : s.val (op (Over.mk (𝟙 U))) = t.val (op (Over.mk (𝟙 U)))) : s = t := by
  apply PresheafOfModules.sections_ext
  intro V
  let f : V.unop ⟶ Over.mk (𝟙 U) := Over.homMk V.unop.hom (by simp)
  rw [← PresheafOfModules.sections_property s f.op,
    ← PresheafOfModules.sections_property t f.op, h]

private theorem exists_local_section_of_finite_trivialization {X : Scheme.{u}}
    {E F : SheafOfModules.{u} X.ringCatSheaf} (p : E ⟶ F) [Epi p]
    {U : X.Opens} {x : X} (hx : x ∈ U) {I : Type u} [Finite I]
    (a : free (R := X.ringCatSheaf.over U) I ≅ F.over U) : ∃ W : X.Opens, x ∈ W ∧
      ∃ s : F.over W ⟶ E.over W, s ≫ p.over W = 𝟙 _ := by
  let R := X.ringCatSheaf
  let t (i : I) : F.val.obj (op U) := ((F.over U).freeHomEquiv a.hom i).val (op (Over.mk (𝟙 U)))
  choose V j s hxV hs using fun i => exists_local_lift p U (t i) x hx
  -- The extra intersection with `U` keeps `W` inside the trivialization even for `I` empty.
  let W := U ⊓ ⨅ i, V i
  have hxW : x ∈ W := by
    refine ⟨hx, ?_⟩
    change x ∈ ((⨅ i, V i : X.Opens) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxV
  let w : W ⟶ U := homOfLE inf_le_left
  let v (i : I) : W ⟶ V i := homOfLE (inf_le_right.trans (iInf_le V i))
  let r (i : I) := sectionOverOfValue E W (E.val.map (v i).op (s i))
  let e := mapFreeIso (overMap R w) I (overMapUnitIso w).symm ≪≫
    (overMap R w).mapIso a ≪≫ (overFunctorMap R w).app F
  have he : (E.over W).freeHomEquiv.symm r ≫ p.over W = e.hom := by
    apply (F.over W).freeHomEquiv.injective
    funext i
    apply sectionsOver_ext
    rw [freeHomEquiv_comp_apply, Equiv.apply_symm_apply]
    change p.val.app (op W) (E.val.map (𝟙 W).op (E.val.map (v i).op (s i))) = _
    have hid (z : E.val.obj (op W)) : E.val.map (𝟙 W).op z = z := by
      rw [op_id, PresheafOfModules.map_id, ModuleCat.restrictScalarsId'_inv_app,
        ModuleCat.restrictScalarsId'App_inv_apply]
    rw [hid (E.val.map (v i).op (s i)), PresheafOfModules.naturality_apply p.val (v i).op (s i),
      hs i, ← PresheafOfModules.map_comp_apply]
    change F.val.map w.op (t i) =
      (ιFree i ≫ e.hom).val.app (op (Over.mk (𝟙 W))) (1 : X.presheaf.obj (op W))
    simp only [e, Iso.trans_hom, ιFree_mapFreeIso_hom_assoc, Functor.mapIso_hom,
      ← Functor.map_comp_assoc]
    let l : Over.mk w ⟶ Over.mk (𝟙 U) := Over.homMk w (by simp)
    exact PresheafOfModules.sections_property ((F.over U).freeHomEquiv a.hom i) l.op
  exact ⟨W, hxW, e.inv ≫ (E.over W).freeHomEquiv.symm r, by simp [he]⟩

/-- An epimorphism onto a finite locally free sheaf admits a right inverse near every point. -/
@[tasep_schubert "lem_geometry_local_splitting"]
theorem exists_local_section_of_epi {X : Scheme.{u}} {E F : X.Modules} (p : E ⟶ F) [Epi p]
    (hF : IsVectorBundle F) (x : X) : ∃ U : X.Opens, x ∈ U ∧
      ∃ s : F.over U ⟶ E.over U,
        s ≫ (SheafOfModules.overFunctor X.ringCatSheaf U).map p = 𝟙 _ := by
  obtain ⟨U, hx, I, hI, ⟨a⟩⟩ := exists_finite_trivialization hF x
  exact @exists_local_section_of_finite_trivialization X E F p ‹Epi p› U x hx I hI a

end TasepSchubert.Tower
