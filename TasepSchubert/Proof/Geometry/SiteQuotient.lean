/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.MatrixLocus
public import TasepSchubert.Proof.Geometry.IncidenceAmbient
import Mathlib.Logic.Equiv.Sum
import TasepSchubert.Proof.Geometry.SiteCard
import TasepSchubert.Proof.Tower.ConstructionFlags
import TasepSchubert.Proof.Tower.StepBundles

/-!
# The constant site ambient and its quotient

The selected coordinates in the shifted coordinate bundle are exactly the site
coordinates of Lemma 6.1. The complementary coordinates split this ambient inclusion
on every scheme. The quotient theorem takes the sheaf-level containment as a
factorization; it does not infer containment from complex points.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Tower MatrixLocus

set_option backward.isDefEq.respectTransparency false

variable (Y : Scheme) {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n)

/-- The free sheaf with basis the site's allowed coordinates from Lemma 6.1. -/
abbrev constantSiteBundle : Y.Modules := SheafOfModules.free (SiteVectorCoordinate w c)

/-- The coordinate inclusion of the paper's `V_c` into the shifted coordinate bundle. -/
def constantSiteInclusion : constantSiteBundle Y w c ⟶
    shiftBundle (SheafOfModules.free (R := Y.ringCatSheaf) (Fin (n - 1))) (moveNumber w) :=
  SheafOfModules.freeMap Subtype.val ≫ (shiftBundleFreeIso (Iso.refl _) (moveNumber w)).inv

private theorem site_free_rank {I : Type} [Fintype I] :
    HasRank (SheafOfModules.free (R := Y.ringCatSheaf) I) (Fintype.card I) :=
  ⟨(SheafOfModules.free.generatingSections I).localGeneratorsData, inferInstance,
    fun _ => ⟨Fintype.equivFin I⟩⟩

/-- The rank is the number of moves plus the length of the strict suffix at the site. -/
theorem constantSiteBundle_rank (hn : 3 ≤ n) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    HasRank (constantSiteBundle Y w c) (moveNumber w + (n - (c.val + 1))) := by
  rw [← card_siteVectorCoordinate hn w hw c]
  exact site_free_rank Y

private theorem freeCoordinateInclusion_isSubbundle {I : Type} [Finite I]
    (p : I → Prop) :
    let a := SheafOfModules.freeMap (R := Y.ringCatSheaf) (Subtype.val : {i // p i} → I)
    Mono a ∧ IsVectorBundle (cokernel a) := by
  classical
  let L : Y.Modules := SheafOfModules.free {i // p i}
  let R : Y.Modules := SheafOfModules.free {i // ¬p i}
  let a := SheafOfModules.freeMap (R := Y.ringCatSheaf) (Subtype.val : {i // p i} → I)
  let e : L ⊞ R ≅ SheafOfModules.free I := biprod.isoCoprod _ _ ≪≫
    SheafOfModules.freeSumIso _ _ ≪≫
      (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso (Equiv.sumCompl p).toIso
  let l : L ⟶ L ⊞ R := biprod.inl
  have he : l ≫ e.hom = a := by
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan {i // p i})
    intro j
    simp only [SheafOfModules.freeCofan_inj, Iso.trans_hom, biprod_isoCoprod_hom,
      Functor.mapIso_hom, SheafOfModules.freeFunctor_map, biprod.desc_comp, biprod.inl_desc,
      SheafOfModules.ιFree_freeMap, L, R, l, e, a]
    rw [SheafOfModules.inl_freeSumIso_hom_assoc]
    simp
  have : Mono l := inferInstanceAs (Mono (biprod.inl : L ⟶ L ⊞ R))
  have : IsIso e.hom := e.isIso_hom
  have hm : Mono a := he ▸ mono_comp l e.hom
  let f := cokernelIsoOfEq he.symm ≪≫ cokernelCompIsIso e.hom l ≪≫
    Stacks.Chow.GenuineChern.cokernelIsoOfShortExact
      (ShortComplex.Splitting.ofHasBinaryBiproduct L R).shortExact
  let : Fintype {i // ¬ p i} := Fintype.ofFinite _
  exact ⟨hm, (hasRank_of_iso f.symm (site_free_rank (I := {i // ¬p i}) Y)).isVectorBundle⟩

/-- The site's ambient is a subbundle of the whole shifted coordinate bundle. -/
theorem constantSiteInclusion_isSubbundle : Mono (constantSiteInclusion Y w c) ∧
    IsVectorBundle (cokernel (constantSiteInclusion Y w c)) := by
  classical
  let p (i : Fin (moveNumber w + 1) × Fin (n - 1)) : Prop :=
    i.1.val < siteMultiplicity w (movedLabel w) c (i.2.castLE (Nat.sub_le n 1)).rev
  let a := SheafOfModules.freeMap (R := Y.ringCatSheaf) (Subtype.val : {i // p i} → _)
  let iso := shiftBundleFreeIso (S := Y) (J := Fin (n - 1)) (Iso.refl _) (moveNumber w)
  let e := iso.inv
  have : IsIso e := iso.isIso_inv
  obtain ⟨hm, hq⟩ := freeCoordinateInclusion_isSubbundle Y p
  change Mono (a ≫ e) ∧ IsVectorBundle (cokernel (a ≫ e))
  exact ⟨mono_comp _ _, (Bridge.isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso (cokernelCompIsIso e a).symm
      (h := (Bridge.isVectorBundle_iff _).mp hq))⟩

/-- Once the inclusion of the relevant tower term factors through the site ambient,
its quotient there is a vector bundle of the expected rank and is globally generated. -/
theorem constantSiteQuotient_of_factorization {r : ℕ}
    (W : BundleFlag (shiftBundle (SheafOfModules.free (R := Y.ringCatSheaf) (Fin (n - 1)))
      (moveNumber w)) r) (q : Fin (r + 1))
    (a : W.obj q ⟶ constantSiteBundle Y w c)
    (ha : a ≫ constantSiteInclusion Y w c = W.incl q)
    (hn : 3 ≤ n) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    Mono a ∧ HasRank (cokernel a) (moveNumber w + (n - (c.val + 1)) - q.val) ∧
      IsGloballyGenerated (cokernel a) := by
  have := W.mono q
  have hm := mono_of_mono_fac ha
  obtain ⟨hb, hV⟩ := constantSiteInclusion_isSubbundle Y w c
  have hQ := isVectorBundle_cokernel_of_comp a (constantSiteInclusion Y w c)
    (ha.symm ▸ W.quotientBundle q) hV
  have : Epi (cokernel.π a) := inferInstance
  exact ⟨hm, hasRank_cokernel_sub a q.val _ (W.rank q) (constantSiteBundle_rank Y w c hn hw) hQ,
    ⟨(SheafOfModules.free.generatingSections (SiteVectorCoordinate w c)).ofEpi
      (cokernel.π a)⟩⟩

/-- The paper's site rank formula with zero-based site labels. -/
theorem siteQuotient_rank_arithmetic {m : ℕ} (A : ExtractionData n m) :
    m + (n - (c.val + 1)) - (siteIndex A c).val = n - 1 - A.p c := by
  have hq : m - c.val ≤ A.q c := by
    unfold ExtractionData.q
    let e : Fin (m - c.val) ↪ Fin m := Fin.castLEEmb (Nat.sub_le ..)
    calc
      _ = (Finset.univ.map e).card := by simp
      _ ≤ _ := Finset.card_le_card (by
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hi := i.isLt
        have hc := c.isLt
        change c.val + 1 ≤ min n (A.r (e i) + 1 + (m - (i.val + 1)))
        exact le_min (by omega) (by omega))
  change m + (n - (c.val + 1)) - A.q c = n - 1 - A.p c
  have hc := c.isLt
  unfold ExtractionData.p
  omega

/-- The constant site ambient inclusion pulled back along the tower projection. -/
def pulledSiteInclusion {S Y : Scheme} (p : Y ⟶ S) :=
  (Scheme.Modules.pullback p).map (constantSiteInclusion S w c)

/-- Once Lemma 6.1 is available as a scheme-level factorization on the tower,
its site quotient has rank `n - 1 - p_c` and is generated by the constant coordinates. -/
theorem pulledSiteQuotient_of_factorization {S Y : Scheme} (p : Y ⟶ S)
    {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n)
    (W : BundleFlag ((Scheme.Modules.pullback p).obj
      (shiftBundle (SheafOfModules.free (R := S.ringCatSheaf) (Fin (n - 1))) (moveNumber w)))
      (moveNumber w))
    (a : W.obj (siteIndex (extractionData w) c) ⟶
      (Scheme.Modules.pullback p).obj (constantSiteBundle S w c))
    (ha : a ≫ pulledSiteInclusion (S := S) (w := w) (c := c) p = W.incl _) (hn : 3 ≤ n)
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    Mono a ∧ HasRank (cokernel a) (n - 1 - (extractionData w).p c) ∧
      IsGloballyGenerated (cokernel a) := by
  let j := siteIndex (extractionData w) c
  have := W.mono j
  have hm := mono_of_mono_fac ha
  obtain ⟨h₀, h₁⟩ := constantSiteInclusion_isSubbundle S w c
  obtain ⟨hb, hV⟩ := mono_and_vectorBundle_pullback p (constantSiteInclusion S w c) h₀ h₁
  let b := pulledSiteInclusion (S := S) (w := w) (c := c) p
  have : Mono b := hb
  have hQ := isVectorBundle_cokernel_of_comp a b (ha.symm ▸ W.quotientBundle j) hV
  have hR := hasRank_cokernel_sub a j.val _ (W.rank j)
    ((constantSiteBundle_rank S w c hn hw).pullback p) hQ
  let e := pullbackFreeIso p (Iso.refl (constantSiteBundle S w c))
  let G := (SheafOfModules.GeneratingSections.equivOfIso e.symm)
    (SheafOfModules.free.generatingSections (SiteVectorCoordinate w c))
  have : Epi (cokernel.π a) := inferInstance
  refine ⟨hm, ?_, ⟨G.ofEpi (cokernel.π a)⟩⟩
  simpa only [j, siteQuotient_rank_arithmetic] using hR

end TasepSchubert.Geometry
