/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerRestriction
public import StacksFrontier.AlgebraicGeometry.Groupoids.CoinductionAdjunction.Adjunction
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.LocallyFreeSmooth
public import TasepSchubert.Bridge.ProjectiveLines

/-!
# Comparing presentations of the projective bundle of lines

Let `E` be a sheaf of modules on a scheme `S`. A scheme `p : P ⟶ S` with a line inclusion
`i : L ⟶ p^* E` satisfying `Chow.IsProjectiveBundleOfLines` represents line subbundles of
pullbacks of `E`. Any two such schemes over `S` are isomorphic over `S`, compatibly with their
tautological lines, and each carries the projective tower structure of the Stacks projective
bundle.

## Main results

* `exists_iso_projectiveLines`: two schemes satisfying `Chow.IsProjectiveBundleOfLines` for `E`
  are isomorphic over `S`, by an isomorphism identifying their tautological line inclusions.
* `projectiveTower_of_lines`: if `E` has rank `n + 1`, then the projection of such a scheme is
  proper and smooth of relative dimension `n`, and it is a locally projective tower with
  hyperplane bundle the dual of the tautological line.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory Scheme.Modules
open Stacks.Algebraization (pullbackObjFactorIso pullbackObjFactorIso_naturality)
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.Chow (bundle bundleProj bundleTwist IsLocallyProjectiveTower)

universe u

private abbrev LineLift {S P T : Scheme.{u}} {E : S.Modules} {p : P ⟶ S} {t : T ⟶ S}
    {L : P.Modules} {M : T.Modules} (j : M ⟶ (pullback t).obj E)
    (i : L ⟶ (pullback p).obj E) (g : T ⟶ P) :=
  ∃ (h : g ≫ p = t) (e : M ≅ (pullback g).obj L),
    e.hom ≫ (pullback g).map i ≫ (pullbackObjFactorIso E g h).hom = j

private theorem lineLift_id {S P : Scheme.{u}} {E : S.Modules} {p : P ⟶ S}
    {L : P.Modules} (i : L ⟶ (pullback p).obj E) : LineLift i i (𝟙 P) := by
  refine ⟨Category.id_comp _, ((pullbackId P).app L).symm, ?_⟩
  have h : (pullbackObjFactorIso E (𝟙 P) (Category.id_comp p)).hom =
      (pullbackId P).hom.app ((pullback p).obj E) := by
    change (Scheme.Modules.pullbackComp _ _).hom.app E ≫ (pullbackCongr _).hom.app E = _
    rw [← Stacks.Groupoids.GroupoidScheme.pullbackComp_id_left_app p E, Iso.hom_inv_id_app_assoc]
  rw [h, (pullbackId P).hom.naturality]
  simp

private theorem lineLift_comp {S P Q T : Scheme.{u}} {E : S.Modules}
    {p : P ⟶ S} {q : Q ⟶ S} {t : T ⟶ S} {L : P.Modules} {M : Q.Modules} {N : T.Modules}
    {i : L ⟶ (pullback p).obj E} {j : M ⟶ (pullback q).obj E} {k : N ⟶ (pullback t).obj E}
    {f : T ⟶ Q} {g : Q ⟶ P} (hf : LineLift k j f) (hg : LineLift j i g) :
    LineLift k i (f ≫ g) := by
  obtain ⟨hf, e, he⟩ := hf
  obtain ⟨hg, d, hd⟩ := hg
  have hfg : (f ≫ g) ≫ p = t := by rw [Category.assoc, hg, hf]
  refine ⟨hfg, e ≪≫ (pullback f).mapIso d ≪≫ (pullbackComp f g).app L, ?_⟩
  have hc := pullbackObjFactorIso_naturality E p f (rfl : f ≫ g = f ≫ g) hfg hg hf
  have hr (A : P.Modules) : (pullbackObjFactorIso A f (rfl : f ≫ g = f ≫ g)).hom =
      (pullbackComp f g).hom.app A := by
    simp [pullbackObjFactorIso, Stacks.Algebraization.pullbackFactorIso, pullbackCongr]
  rw [hr] at hc
  rw [← he, ← hd]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← (pullbackComp f g).hom.naturality_assoc i, ← hc]
  rfl

/-- Two bundles with universal line inclusions are isomorphic, over the base and compatibly
with their tautological lines. -/
theorem exists_iso_projectiveLines {S P Q : Scheme.{u}} {E : S.Modules} {p : P ⟶ S} {q : Q ⟶ S}
    {L : P.Modules} {M : Q.Modules} {i : L ⟶ (pullback p).obj E} {j : M ⟶ (pullback q).obj E}
    (hp : Chow.IsProjectiveBundleOfLines p E i) (hq : Chow.IsProjectiveBundleOfLines q E j) :
    ∃ (e : P ≅ Q) (h : e.hom ≫ q = p) (d : L ≅ (pullback e.hom).obj M),
      d.hom ≫ (pullback e.hom).map j ≫ (pullbackObjFactorIso E e.hom h).hom = i := by
  have hPQ : ∃! f, LineLift i j f := hq.2.2 _ _ _ i hp.2.1
  have hQP : ∃! g, LineLift j i g := hp.2.2 _ _ _ j hq.2.1
  have hPP : ∃! f, LineLift i i f := hp.2.2 _ _ _ i hp.2.1
  have hQQ : ∃! g, LineLift j j g := hq.2.2 _ _ _ j hq.2.1
  obtain ⟨f, hf, -⟩ := hPQ
  obtain ⟨g, hg, -⟩ := hQP
  exact ⟨⟨f, g, hPP.unique (lineLift_comp hf hg) (lineLift_id i),
    hQQ.unique (lineLift_comp hg hf) (lineLift_id j)⟩, hf⟩

/-- If `p` and `i` satisfy `Chow.IsProjectiveBundleOfLines` for a sheaf `E` of rank `n + 1`,
then `p` is proper and smooth of relative dimension `n`, and is a locally projective tower of
length `n` with hyperplane bundle the dual of `L`. -/
theorem projectiveTower_of_lines {S P : Scheme.{u}} {E : S.Modules} {p : P ⟶ S}
    {L : P.Modules} {i : L ⟶ (pullback p).obj E} (hp : Chow.IsProjectiveBundleOfLines p E i)
    (n : ℕ) (hr : Chow.HasRank E (n + 1)) :
    ∃ _ : IsProper p, Smooth p ∧ AlgebraicGeometry.RelativeDimension p n ∧
      IsLocallyProjectiveTower n p (dualSheaf L) := by
  have hE := (hasRank_iff E (n + 1)).mp hr
  have := finLocFree_of_rank hE
  let G := dualSheaf E
  have hG : FinLocFreeOfRank G (n + 1) := isFiniteLocallyFreeOfRank_dualSheaf E (n + 1) hE
  have := finLocFree_of_rank hG
  obtain ⟨e, he, d, -⟩ := exists_iso_projectiveLines hp (isProjectiveBundleOfLines_lineIncl E)
  let H := bundleTwist G
  have hH : FinLocFree H := finLocFree_of_rank (Stacks.Chow.isFiniteLocallyFreeOfRank_bundleTwist G)
  have hHd : FinLocFree (dualSheaf H) := isFiniteLocallyFree_dualSheaf H hH
  have := isIso_pdm e.hom (dualSheaf H)
  have := isIso_toDoubleDual_of_isFiniteLocallyFree H
  let t : dualSheaf L ≅ (pullback e.hom).obj H := dualSheafIsoOfIso d.symm ≪≫
    (asIso (pdm e.hom (dualSheaf H))).symm ≪≫
      (pullback e.hom).mapIso (asIso (toDoubleDual H)).symm
  have hs : Smooth (bundleProj G) := Stacks.Chow.smooth_bundleProj G n
  have hsp : Smooth p := he ▸ inferInstanceAs (Smooth (e.hom ≫ bundleProj G))
  have hpp : IsProper p := he ▸ inferInstanceAs (IsProper (e.hom ≫ bundleProj G))
  exact ⟨hpp, hsp, AlgebraicGeometry.relativeDimension_of_iso_over e _ _ he
    (Stacks.Chow.relativeDimension_bundleProj G n), (Stacks.Chow.isLocallyProjectiveTower_bundle
      G n).of_isPullback (IsPullback.of_horiz_isIso (g := 𝟙 S)
        ⟨he.trans (Category.comp_id p).symm⟩) t⟩

end TasepSchubert.Bridge
