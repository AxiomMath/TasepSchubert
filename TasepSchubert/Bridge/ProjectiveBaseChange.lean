/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
public import TasepSchubert.Bridge.ProjectiveLinesCompare

/-!
# The bundle of lines under base change

Restricting a tautological inclusion to the fibre product represents the same functor for
the restricted bundle. We track the canonical pullback isomorphisms in the inclusion; this
makes its universal line exactly the pullback of the original one.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Algebraization (pullbackObjFactorIso pullbackObjFactorIso_naturality)
open Scheme.Modules hiding pullback

universe u

local notation "pb" => Scheme.Modules.pullback

/-- Pulling back a rank trivialization preserves its rank. -/
theorem hasRank_pullback {S T : Scheme.{u}} (f : T ⟶ S) {F : S.Modules} {r : ℕ}
    (h : Chow.HasRank F r) : Chow.HasRank ((pb f).obj F) r :=
  (hasRank_iff _ _).mpr (@AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback _ _ f _ _
    ((hasRank_iff _ _).mp h))

/-- A line subbundle stays one after any base change, since the quotient is locally free. -/
theorem isLineSubbundle_pullback {S T : Scheme.{u}} (f : T ⟶ S) {L E : S.Modules} {j : L ⟶ E}
    (h : Chow.IsLineSubbundle j) : Chow.IsLineSubbundle ((pb f).map j) := by
  obtain ⟨hm, hr, hc⟩ := h
  let K := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hK : K.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact j)
    hm (inferInstanceAs (Epi (cokernel.π j)))
  have : FinLocFree K.X₃ := (isVectorBundle_iff _).mp hc
  have hT := shortExact_map_pullback_of_isFiniteLocallyFree f K hK
  let e : cokernel ((pb f).map j) ≅ (pb f).obj K.X₃ :=
    Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hT
  exact ⟨hT.mono_f, hasRank_pullback f hr, (isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e.symm
      (h := finLocFree_pullback f K.X₃))⟩

/-- Changing the ambient sheaf by an isomorphism preserves the subbundle condition. -/
theorem isLineSubbundle_comp_iso {S : Scheme.{u}} {L E F : S.Modules} {j : L ⟶ E}
    (h : Chow.IsLineSubbundle j) (e : E ≅ F) : Chow.IsLineSubbundle (j ≫ e.hom) := by
  obtain ⟨hm, hr, hc⟩ := h
  exact ⟨inferInstance, hr, (isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso (cokernelCompIsIso e.hom j).symm
      (h := (isVectorBundle_iff _).mp hc))⟩

section Square

variable {S Z P W : Scheme.{u}} {E : S.Modules} {L : P.Modules} {p : P ⟶ S} {i : Z ⟶ S}
  {q : W ⟶ Z} {u : W ⟶ P} (w : u ≫ p = q ≫ i) (j : L ⟶ (pb p).obj E)

/-- The line inclusion in a base-changed bundle. -/
noncomputable def lineBaseChange : (pb u).obj L ⟶ (pb q).obj ((pb i).obj E) :=
  (pb u).map j ≫ (pullbackObjFactorIso E u w).hom ≫ (pullbackComp q i).inv.app E

private theorem factorIso_refl {A B D : Scheme.{u}} (g : A ⟶ B) (b : B ⟶ D) (F : D.Modules) :
    (pullbackObjFactorIso F g (rfl : g ≫ b = g ≫ b)).hom = (pullbackComp g b).hom.app F := by
  simp [pullbackObjFactorIso, Stacks.Algebraization.pullbackFactorIso, pullbackCongr]

private theorem lineBaseChange_comparison {T : Scheme.{u}} {f : T ⟶ Z} (g : T ⟶ W)
    (h : g ≫ q = f) (h' : (g ≫ u) ≫ p = f ≫ i) :
    (pb g).map (lineBaseChange w j) ≫ (pullbackObjFactorIso ((pb i).obj E) g h).hom ≫
        (pullbackComp f i).hom.app E =
      (pullbackComp g u).hom.app L ≫ (pb (g ≫ u)).map j ≫
        (pullbackObjFactorIso E (g ≫ u) h').hom := by
  have hgi : g ≫ q ≫ i = f ≫ i := by rw [← Category.assoc, h]
  have h₁ := pullbackObjFactorIso_naturality E p g (rfl : g ≫ u = g ≫ u) h' w hgi
  have h₂ := pullbackObjFactorIso_naturality E i g h rfl rfl hgi
  rw [factorIso_refl] at h₁
  simp only [factorIso_refl] at h₂
  rw [← h₂, lineBaseChange]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc _ ((pullbackComp q i).inv.app E), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, h₁,
    ← (pullbackComp g u).hom.naturality_assoc j]
  rfl

private theorem lineBaseChange_lift_iff {T : Scheme.{u}} {f : T ⟶ Z} (g : T ⟶ W)
    (h : g ≫ q = f) (h' : (g ≫ u) ≫ p = f ≫ i) {M : T.Modules}
    (t : M ⟶ (pb f).obj ((pb i).obj E)) :
    (∃ e : M ≅ (pb g).obj ((pb u).obj L),
      e.hom ≫ (pb g).map (lineBaseChange w j) ≫ (pullbackObjFactorIso _ g h).hom = t) ↔
    (∃ d : M ≅ (pb (g ≫ u)).obj L, d.hom ≫ (pb (g ≫ u)).map j ≫
      (pullbackObjFactorIso _ (g ≫ u) h').hom = t ≫ (pullbackComp f i).hom.app E) := by
  have hc := lineBaseChange_comparison w j g h h'
  let c := (pullbackComp g u).app L
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e ≪≫ c, ?_⟩
    rw [← he, Iso.trans_hom, Category.assoc]
    simpa only [c, Iso.app_hom, Category.assoc] using congrArg (e.hom ≫ ·) hc.symm
  · rintro ⟨d, hd⟩
    refine ⟨d ≪≫ c.symm, ?_⟩
    have hm : Mono ((pullbackComp f i).hom.app E) :=
      inferInstanceAs (Mono ((pullbackComp f i).app E).hom)
    rw [← cancel_mono ((pullbackComp f i).hom.app E)]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hc, ← hd]
    change d.hom ≫ c.inv ≫ c.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]

/-- A cartesian base change of a representing bundle of lines represents the lines of the
pulled-back vector bundle, with tautological line the pulled-back line. -/
theorem isProjectiveBundleOfLines_baseChange (hsq : IsPullback u q p i)
    (hp : Chow.IsProjectiveBundleOfLines p E j) :
    Chow.IsProjectiveBundleOfLines q ((pb i).obj E) (lineBaseChange hsq.w j) := by
  have : FinLocFree E := (isVectorBundle_iff _).mp hp.1
  let e := (pullbackObjFactorIso E u hsq.w) ≪≫ ((pullbackComp q i).app E).symm
  refine ⟨(isVectorBundle_iff _).mpr (finLocFree_pullback i E), ?_, ?_⟩
  · exact isLineSubbundle_comp_iso (isLineSubbundle_pullback u hp.2.1) e
  · intro T f M t ht
    obtain ⟨a, ⟨ha, d, hd⟩, huniq⟩ := hp.2.2 T (f ≫ i) M
      (t ≫ (pullbackComp f i).hom.app E)
      (isLineSubbundle_comp_iso ht ((pullbackComp f i).app E))
    let g := hsq.lift a f ha
    have hu : g ≫ u = a := hsq.lift_fst _ _ _
    have hq : g ≫ q = f := hsq.lift_snd _ _ _
    have h' : (g ≫ u) ≫ p = f ≫ i := hu ▸ ha
    refine ⟨g, ⟨hq, (lineBaseChange_lift_iff hsq.w j g hq h' t).2 ?_⟩, ?_⟩
    · revert h'
      rw [hu]
      exact fun _ => ⟨d, hd⟩
    · rintro g' ⟨hq', e', he'⟩
      apply hsq.hom_ext
      · rw [hu]
        have h'' : (g' ≫ u) ≫ p = f ≫ i := by
          rw [Category.assoc, hsq.w, ← Category.assoc, hq']
        exact huniq _ ⟨h'', (lineBaseChange_lift_iff hsq.w j g' hq' h'' t).1 ⟨e', he'⟩⟩
      · exact hq'.trans hq.symm

end Square

end TasepSchubert.Bridge
