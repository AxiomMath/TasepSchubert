/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Stalks
import TasepSchubert.Proof.Chow.ProjectiveComparison
import TasepSchubert.Proof.Chow.PullbackRank

/-!
# The projective bundle of a line bundle

The only line subbundle of a line bundle, with locally free quotient, is the whole bundle.
This identifies its projective bundle of lines with the base and its tautological line with
the original bundle after pullback.
-/

public noncomputable section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

/-- The structure sheaf viewed as a module over itself. -/
private abbrev structureModule (S : Scheme.{u}) : S.Modules :=
  SheafOfModules.unit S.ringCatSheaf

/-- Sending every summand to the identity gives a retraction of each individual summand
of a free module sheaf. -/
private def freeToUnit (S : Scheme.{u}) (I : Type u) :
    SheafOfModules.free I ⟶ structureModule S :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I)
    (fun _ => 𝟙 (SheafOfModules.unit S.ringCatSheaf))

set_option backward.isDefEq.respectTransparency false in
/-- The chosen summand followed by `freeToUnit` is the identity. -/
private theorem ιFree_freeToUnit (S : Scheme.{u}) {I : Type u} (i : I) :
    SheafOfModules.ιFree i ≫ freeToUnit S I = 𝟙 (structureModule S) := by
  simpa only [freeToUnit, SheafOfModules.freeCofan_inj] using
    (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := S.ringCatSheaf) I)
      (fun _ => 𝟙 (SheafOfModules.unit S.ringCatSheaf)) i)

set_option backward.isDefEq.respectTransparency false in
/-- A free module sheaf on a singleton is the structure sheaf. -/
private def freeSingletonIso (S : Scheme.{u}) {I : Type u} (e : I ≃ Fin 1) :
    SheafOfModules.free I ≅ structureModule S where
  hom := freeToUnit S I
  inv := SheafOfModules.ιFree (e.symm 0)
  hom_inv_id := by
    apply (SheafOfModules.freeHomEquiv _).injective
    funext i
    have hi : i = e.symm 0 := e.injective (Subsingleton.elim _ _)
    subst i
    change (SheafOfModules.free I).unitHomEquiv
        (SheafOfModules.ιFree (e.symm 0) ≫ freeToUnit S I ≫ SheafOfModules.ιFree (e.symm 0)) =
      (SheafOfModules.free I).unitHomEquiv (SheafOfModules.ιFree (e.symm 0) ≫ 𝟙 _)
    rw [← Category.assoc, ιFree_freeToUnit, Category.id_comp, Category.comp_id]
  inv_hom_id := ιFree_freeToUnit S (e.symm 0)

/-- A free module sheaf on an empty set of generators is zero. -/
private theorem isZero_free_of_isEmpty (S : Scheme.{u}) (I : Type u) [IsEmpty I] :
    IsZero (SheafOfModules.free (R := S.ringCatSheaf) I) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (SheafOfModules.freeHomEquiv _).injective
  funext i
  exact isEmptyElim i

/-- Endomorphisms of the structure module commute, because in every open they are
multiplications by the images of the section `1`. -/
private theorem structureModule_end_comm {S : Scheme.{u}}
    (a b : structureModule S ⟶ structureModule S) :
    a ≫ b = b ≫ a := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  let ev (g : structureModule S ⟶ structureModule S) : Γ(S, U) → Γ(S, U) :=
    fun x => g.app U x
  have happ (g : structureModule S ⟶ structureModule S) (s : Γ(S, U)) :
      ev g s = s * ev g 1 := by
    have h := g.app_smul s (1 : Γ(S, U))
    change ev g (s * 1) = s * ev g 1 at h
    simpa only [mul_one] using h
  let r' : Γ(S, U) := r
  change ev b (ev a r') = ev a (ev b r')
  calc
    ev b (ev a r') = (r' * ev a 1) * ev b 1 := by rw [happ b (ev a r'), happ a r']
    _ = (r' * ev b 1) * ev a 1 := by ac_rfl
    _ = ev a (ev b r') := by rw [happ a (ev b r'), happ b r']

set_option backward.isDefEq.respectTransparency false in
/-- For an inclusion of free lines, a free cokernel must be zero. If it had a summand
isomorphic to the structure module, the projection onto that summand would make the
inclusion zero by commutativity of endomorphisms of the structure module. -/
private theorem isIso_unit_mono_of_free_cokernel {S : Scheme.{u}}
    (a : structureModule S ⟶ structureModule S) [Mono a] {I : Type u}
    (e : cokernel a ≅ SheafOfModules.free I) : IsIso a := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    let r : structureModule S ⟶ structureModule S :=
      cokernel.π a ≫ e.hom ≫ freeToUnit S I
    have : Epi (freeToUnit S I) :=
      (⟨SheafOfModules.ιFree i, ιFree_freeToUnit S i⟩ : SplitEpi (freeToUnit S I)).epi
    have : Epi r := inferInstanceAs (Epi (cokernel.π a ≫ e.hom ≫ freeToUnit S I))
    have ha : a = 0 := by
      apply (cancel_epi r).mp
      rw [structureModule_end_comm r a, comp_zero]
      simp only [r, cokernel.condition_assoc, zero_comp]
    have hz : IsZero (structureModule S) := (isZero_zero _).of_iso (isoZeroOfMonoEqZero ha)
    rw [hz.eq_of_src a (𝟙 _)]
    infer_instance
  · have : IsEmpty I := not_nonempty_iff.mp hI
    have : Epi a := Preadditive.epi_of_isZero_cokernel a ((isZero_free_of_isEmpty S I).of_iso e)
    exact isIso_of_mono_of_epi a

set_option backward.isDefEq.respectTransparency false in
/-- A trivialization over an open subsite gives the same free module on the corresponding
open subscheme. -/
private def restrictIsoFree {X : Scheme.{u}} {L : X.Modules} (U : X.Opens) {I : Type u}
    (a : L.over U ≅ SheafOfModules.free I) :
    L.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I := by
  let E := Scheme.Modules.overEquiv U
  letI : PreservesColimitsOfSize.{u, u} E.functor :=
    E.toAdjunction.leftAdjoint_preservesColimits
  exact ((Scheme.Modules.overFunctorEquiv U).app L).symm ≪≫ E.functor.mapIso a ≪≫
    (SheafOfModules.mapFreeIso E.functor I (U.sheafOfModulesEquivOverUnit X.ringCatSheaf).symm).symm

/-- The local generators on one member of a trivializing cover give a free module there. -/
private def freeOnOpen {X : Scheme.{u}} {L : X.Modules}
    (q : L.LocalGeneratorsData) (hq : q.IsLocallyFreeData) (j : q.I) :
    L.restrict (Scheme.Opens.ι (q.X j)) ≅
      SheafOfModules.free (R := (Scheme.Opens.toScheme (q.X j : X.Opens)).ringCatSheaf)
        (q.generators j).I := by
  have : IsIso (q.generators j).π := hq.isIso j
  exact restrictIsoFree (q.X j) (asIso (q.generators j).π).symm

/-- Restricting a locally trivialized module to a smaller open preserves its free basis
index. -/
private def smallerFree {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens} (h : V ≤ U)
    {I : Type u} (e : L.restrict U.ι ≅ SheafOfModules.free I) :
    L.restrict V.ι ≅ SheafOfModules.free (R := V.toScheme.ringCatSheaf) I := by
  let f := X.homOfLE h
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app L).symm ≪≫
    (Scheme.Modules.restrictFunctorComp f U.ι).app L ≪≫
    (Scheme.Modules.restrictFunctor f).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback f).app _ ≪≫
    SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

set_option backward.isDefEq.respectTransparency false in
/-- Restricting to an open subscheme preserves monomorphisms: its section maps are the
original section maps on the corresponding image opens. -/
private theorem mono_restrict_map {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {L E : X.Modules} (a : L ⟶ E) [Mono a] : Mono ((Scheme.Modules.restrictFunctor f).map a) := by
  let F := Scheme.Modules.toPresheafOfModules X
  have : F.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape _
  have : Mono (F.map a) := F.map_mono a
  apply (Scheme.Modules.toPresheafOfModules Y).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U
  exact PresheafOfModules.injective_of_mono (F.map a) ((f.opensFunctor.op).obj U)

/-- An isomorphism on a neighborhood of every point gives an isomorphism of module sheaves. -/
private theorem isIso_of_restrictLocally {X : Scheme.{u}} {L E : X.Modules} (a : L ⟶ E)
    (h : ∀ x : X, ∃ U : X.Opens,
      x ∈ U ∧ IsIso ((Scheme.Modules.restrictFunctor U.ι).map a)) :
    IsIso a := by
  let L' : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  let E' : TopCat.Sheaf Ab X := ⟨E.presheaf, E.isSheaf⟩
  let a' : L' ⟶ E' := ⟨a.mapPresheaf⟩
  have : IsIso a' := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso a').mpr
    intro x
    obtain ⟨U, hxU, hU⟩ := h x
    let y : U := ⟨x, hxU⟩
    exact (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso U.ι y) a).mp
      (inferInstanceAs (IsIso
        ((Scheme.Modules.toPresheaf U.toScheme ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
          ((Scheme.Modules.restrictFunctor U.ι).map a))))
  have : IsIso ((Scheme.Modules.toPresheaf X).map a) :=
    inferInstanceAs (IsIso ((TopCat.Sheaf.forget Ab X).map a'))
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf X)

set_option backward.isDefEq.respectTransparency false in
/-- If both ends of a monomorphism of modules are free lines and its cokernel is free,
the monomorphism is an isomorphism. -/
private theorem isIso_mono_of_trivializations {S : Scheme.{u}} {L E : S.Modules}
    (a : L ⟶ E) [Mono a] (l : L ≅ structureModule S) (e : E ≅ structureModule S)
    {I : Type u} (q : cokernel a ≅ SheafOfModules.free I) : IsIso a := by
  let b := l.inv ≫ a ≫ e.hom
  have : Mono b := inferInstanceAs (Mono (l.inv ≫ a ≫ e.hom))
  have hb : a ≫ e.hom = l.hom ≫ b := by simp [b]
  have : IsIso b := isIso_unit_mono_of_free_cokernel b ((cokernel.mapIso a b l e hb).symm ≪≫ q)
  have ha : a = l.hom ≫ b ≫ e.inv := by simp [b]
  rw [ha]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A line subbundle of a rank-one bundle is the whole bundle. The local argument only uses
free trivializations and therefore applies on arbitrary test schemes. -/
theorem IsLineSubbundle.isIso_of_hasRank_one {X : Scheme.{u}} {L E : X.Modules}
    {a : L ⟶ E} (ha : IsLineSubbundle a) (hE : HasRank E 1) : IsIso a := by
  obtain ⟨ha, hL, hQ⟩ := ha
  obtain ⟨qL, hqL, hrL⟩ := hL
  obtain ⟨qE, hqE, hrE⟩ := hE
  obtain ⟨qQ, hqQ⟩ := hQ.1.exists_isLocallyFreeData
  apply isIso_of_restrictLocally a
  intro x
  obtain ⟨j, hj⟩ := ((Opens.coversTop_iff X qL.X).mp qL.coversTop).exists_mem x
  obtain ⟨k, hk⟩ := ((Opens.coversTop_iff X qE.X).mp qE.coversTop).exists_mem x
  obtain ⟨m, hm⟩ := ((Opens.coversTop_iff X qQ.X).mp qQ.coversTop).exists_mem x
  obtain ⟨eL⟩ := hrL j
  obtain ⟨eE⟩ := hrE k
  let U : X.Opens := qL.X j ⊓ qE.X k ⊓ qQ.X m
  let F := Scheme.Modules.restrictFunctor U.ι
  refine ⟨U, ⟨⟨hj, hk⟩, hm⟩, ?_⟩
  have : Mono (F.map a) := mono_restrict_map U.ι a
  have hL' : F.obj L ≅ structureModule U.toScheme :=
    smallerFree (inf_le_left.trans inf_le_left) (freeOnOpen qL hqL j) ≪≫
      freeSingletonIso _ eL
  have hE' : F.obj E ≅ structureModule U.toScheme :=
    smallerFree (inf_le_left.trans inf_le_right) (freeOnOpen qE hqE k) ≪≫
      freeSingletonIso _ eE
  have : F.Additive := Functor.additive_of_iso
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
  have hQ' : cokernel (F.map a) ≅ SheafOfModules.free (qQ.generators m).I :=
    (PreservesCokernel.iso F a).symm ≪≫ smallerFree inf_le_right (freeOnOpen qQ hqQ m)
  exact isIso_mono_of_trivializations (F.map a) hL' hE' hQ'

/-- A sheaf of constant finite rank is a vector bundle in the form used by the projective
bundle universal property. -/
theorem HasRank.isVectorBundle {X : Scheme.{u}} {L : X.Modules} {r : ℕ}
    (hL : HasRank L r) : IsVectorBundle L := by
  refine ⟨hL.isLocallyFree, ?_⟩
  obtain ⟨q, _, hr⟩ := hL
  have hq : q.shrink.IsFiniteType := by
    constructor
    intro j
    obtain ⟨h⟩ := hr j.property.choose
    exact ⟨Finite.of_equiv (Fin r) h.symm⟩
  change SheafOfModules.IsFiniteType (R := X.ringCatSheaf) L
  constructor
  exact ⟨q.shrink, hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- A zero sheaf is a bundle of rank zero. -/
theorem hasRank_zero_of_isZero {X : Scheme.{u}} {Q : X.Modules} (hQ : IsZero Q) :
    HasRank Q 0 := by
  let I := ULift.{u} (Fin 0)
  let e := (isZero_free_of_isEmpty X I).iso hQ
  let G := (SheafOfModules.free.generatingSections I).ofEpi e.hom
  have : IsIso G.π := by
    change IsIso (((SheafOfModules.free.generatingSections I).ofEpi e.hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    infer_instance
  let q := G.localGeneratorsData
  refine ⟨q, ?_, fun j => ⟨Equiv.ulift⟩⟩
  constructor
  intro j
  change IsIso ((G.map (SheafOfModules.pushforward (𝟙 (X.ringCatSheaf.over j))) (Iso.refl _)).π)
  infer_instance

/-- An isomorphism with rank-one source is a line subbundle. -/
private theorem isLineSubbundle_of_iso {X : Scheme.{u}} {E L : X.Modules}
    (i : L ⟶ E) [IsIso i] (hL : HasRank L 1) : IsLineSubbundle i :=
  ⟨inferInstance, hL, (hasRank_zero_of_isZero (isZero_cokernel_of_epi i)).isVectorBundle⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pullback composition comparison with an identity at the target cancels the
inverse identity comparison on the bundle. -/
private theorem pullbackComp_id_cancel {T S : Scheme.{u}} (f : T ⟶ S) (E : S.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId S).app E).inv ≫
      (Scheme.Modules.pullbackComp f (𝟙 S)).hom.app E ≫
      (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app E = 𝟙 _ := by
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality f) E
  have he : (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app E =
      (Scheme.Modules.pullbackComp f (𝟙 S)).inv.app E ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId S).hom.app E) := by
    convert h.symm using 1
    · simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
    · simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
      exact congrArg (fun k => (Scheme.Modules.pullbackComp f (𝟙 S)).inv.app E ≫ k)
        (Category.comp_id ((Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackId S).hom.app E))).symm
  rw [he, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  rw [show (Scheme.Modules.pullbackId S).hom.app E =
    ((Scheme.Modules.pullbackId S).app E).hom by rfl, Iso.inv_hom_id]
  exact (Scheme.Modules.pullback f).map_id E

set_option backward.isDefEq.respectTransparency false in
/-- The base itself represents lines in a rank-one bundle, with the bundle itself as its
universal line. -/
theorem isProjectiveBundleOfLines_id_of_hasRank_one {S : Scheme.{u}} {E : S.Modules}
    (hE : HasRank E 1) : IsProjectiveBundleOfLines (𝟙 S) E
      ((Scheme.Modules.pullbackId S).app E).inv := by
  refine ⟨hE.isVectorBundle, isLineSubbundle_of_iso _ hE, ?_⟩
  intro T f L j hj
  have : IsIso j := hj.isIso_of_hasRank_one (hE.pullback f)
  refine ⟨f, ⟨Category.comp_id f, asIso j, ?_⟩, ?_⟩
  · rw [asIso_hom, pullbackComp_id_cancel, Category.comp_id]
  · rintro g ⟨h, _, _⟩
    exact (Category.comp_id g).symm.trans h

/-- Any representing projective bundle of lines in a rank-one bundle projects
isomorphically to its base. -/
theorem IsProjectiveBundleOfLines.isIso_of_hasRank_one {P S : Scheme.{u}}
    {p : P ⟶ S} {E : S.Modules} {L : P.Modules} {i : L ⟶ (Scheme.Modules.pullback p).obj E}
    (hp : IsProjectiveBundleOfLines p E i) (hE : HasRank E 1) : IsIso p := by
  obtain ⟨e, he, _, _⟩ := hp.exists_iso (isProjectiveBundleOfLines_id_of_hasRank_one hE)
  rw [← he, Category.comp_id]
  infer_instance

/-- The tautological inclusion in the pullback of a rank-one bundle is an isomorphism. -/
theorem IsProjectiveBundleOfLines.isIso_inclusion_of_hasRank_one {P S : Scheme.{u}}
    {p : P ⟶ S} {E : S.Modules} {L : P.Modules} {i : L ⟶ (Scheme.Modules.pullback p).obj E}
    (hp : IsProjectiveBundleOfLines p E i) (hE : HasRank E 1) : IsIso i :=
  hp.2.1.isIso_of_hasRank_one (hE.pullback p)

end TasepSchubert.Chow
