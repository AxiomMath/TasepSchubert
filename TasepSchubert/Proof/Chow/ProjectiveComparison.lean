/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Comparing representations of lines and incidence flags

The universal property of the bundle of lines compares its tautological line with a test
line after inverse image. Such comparisons can be composed. Applying uniqueness in both
directions identifies any two presentations over the same base. The argument is componentwise
for flags; taking cokernels also identifies the successive quotient lines.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Scheme.Modules

universe u

variable {X Y Z S : Scheme.{u}}

/-- Canonical inverse-image comparison for a triangle of schemes over a common base. -/
private noncomputable abbrev overPull {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ q = p) :=
  pullbackComp f q ≪≫ pullbackCongr h

/-- Pasting triangles of inverse images gives the comparison for the composite. -/
private theorem overPull_comp {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f ≫ q = p) (hg : g ≫ r = q) (E : S.Modules) :
    (pullback f).map ((overPull g hg).hom.app E) ≫ (overPull f hf).hom.app E =
      (pullbackComp f g).hom.app ((pullback r).obj E) ≫
        (overPull (f ≫ g) (by simp [Category.assoc, hg, hf])).hom.app E := by
  subst p q
  have h := NatTrans.congr_app (pseudofunctor_associativity f g r) E
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at h
  simp only [overPull, pullbackCongr, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
    eqToHom_app, eqToHom_refl, Category.comp_id]
  rw [← cancel_epi ((pullback f).map ((pullbackComp g r).inv.app E)),
    ← cancel_epi ((pullbackComp f (g ≫ r)).inv.app E)]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  rw [reassoc_of% h]
  simp

/-- The pullback comparison for an identity triangle is the usual identity unitor. -/
private theorem overPull_id (p : X ⟶ S) (E : S.Modules) :
    (overPull (𝟙 X) (Category.id_comp p)).hom.app E =
      (pullbackId X).hom.app ((pullback p).obj E) := by
  have h := NatTrans.congr_app (pseudofunctor_right_unitality p) E
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at h
  simp only [overPull, pullbackCongr, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app]
  rw [← cancel_epi ((pullbackComp (𝟙 X) p).inv.app E), Iso.inv_hom_id_app_assoc]
  exact h.symm

/-- A classifying map and its comparison of subbundles, written without naming a functor
of points. -/
private abbrev LineComparison {E : S.Modules} {p : X ⟶ S} {q : Y ⟶ S} {L : X.Modules}
    {M : Y.Modules} (i : L ⟶ (pullback p).obj E) (j : M ⟶ (pullback q).obj E)
    (f : X ⟶ Y) := ∃ (hf : f ≫ q = p) (e : L ≅ (pullback f).obj M),
      e.hom ≫ (pullback f).map j ≫ (overPull f hf).hom.app E = i

/-- The identity classifies the universal line itself. -/
private theorem lineComparison_id {E : S.Modules} {p : X ⟶ S} {L : X.Modules}
    (i : L ⟶ (pullback p).obj E) : LineComparison i i (𝟙 X) := by
  refine ⟨Category.id_comp p, ((pullbackId X).app L).symm, ?_⟩
  rw [overPull_id, (pullbackId X).hom.naturality]
  simp

/-- Two composable line comparisons give one for the composite, including the same ambient
inclusion after pulling back twice. -/
private theorem lineComparison_comp {E : S.Modules} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules} {i : L ⟶ (pullback p).obj E}
    {j : M ⟶ (pullback q).obj E} {k : N ⟶ (pullback r).obj E} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h₁ : LineComparison i j f) (h₂ : LineComparison j k g) : LineComparison i k (f ≫ g) := by
  obtain ⟨hf, a, ha⟩ := h₁
  obtain ⟨hg, b, hb⟩ := h₂
  refine ⟨by simp [Category.assoc, hg, hf],
    a ≪≫ (pullback f).mapIso b ≪≫ (pullbackComp f g).app N, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← NatTrans.naturality_assoc]
  change a.hom ≫ (pullback f).map b.hom ≫ (pullback f).map ((pullback g).map k) ≫
    (pullbackComp f g).hom.app ((pullback r).obj E) ≫
    (overPull (f ≫ g) (by simp [Category.assoc, hg, hf])).hom.app E = i
  rw [← overPull_comp f g hf hg E, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, hb]
  exact ha

/-- Any two representations of the lines of a bundle are isomorphic over the base, and
the isomorphism identifies the tautological inclusions after inverse image. -/
theorem IsProjectiveBundleOfLines.exists_iso {E : S.Modules} {p : X ⟶ S} {q : Y ⟶ S}
    {L : X.Modules} {M : Y.Modules} {i : L ⟶ (pullback p).obj E} {j : M ⟶ (pullback q).obj E}
    (hX : IsProjectiveBundleOfLines p E i) (hY : IsProjectiveBundleOfLines q E j) :
    ∃ (e : X ≅ Y) (h : e.hom ≫ q = p) (a : L ≅ (pullback e.hom).obj M),
      a.hom ≫ (pullback e.hom).map j ≫ (pullbackComp e.hom q).hom.app E ≫
        (pullbackCongr h).hom.app E = i := by
  obtain ⟨f, hf, _⟩ : ∃! f, LineComparison i j f := hY.2.2 X p L i hX.2.1
  obtain ⟨g, hg, _⟩ : ∃! g, LineComparison j i g := hX.2.2 Y q M j hY.2.1
  have h₁ : f ≫ g = 𝟙 X := (hX.2.2 X p L i hX.2.1).unique
    (lineComparison_comp hf hg) (lineComparison_id i)
  have h₂ : g ≫ f = 𝟙 Y := (hY.2.2 Y q M j hY.2.1).unique
    (lineComparison_comp hg hf) (lineComparison_id j)
  obtain ⟨h, a, ha⟩ := hf
  exact ⟨⟨f, g, h₁, h₂⟩, h, a, ha⟩

/-- A map over the base identifies the two flags as embedded subbundles after pullback. -/
@[expose] def BundleFlag.MatchesAlong {V : S.Modules} {p : X ⟶ S} {q : Y ⟶ S} {m : ℕ}
    (U : BundleFlag ((pullback p).obj V) m) (W : BundleFlag ((pullback q).obj V) m)
    (f : X ⟶ Y) (hf : f ≫ q = p) : Prop :=
  ∀ j, ∃ e : U.obj j ≅ (pullback f).obj (W.obj j),
    e.hom ≫ (pullback f).map (W.incl j) ≫ (pullbackComp f q).hom.app V ≫
      (pullbackCongr hf).hom.app V = U.incl j

/-- The identity compares every member of a flag to itself. -/
theorem BundleFlag.matchesAlong_id {V : S.Modules} {p : X ⟶ S} {m : ℕ}
    (W : BundleFlag ((pullback p).obj V) m) : W.MatchesAlong W (𝟙 X) (Category.id_comp p) :=
  fun j => (lineComparison_id (W.incl j)).choose_spec

/-- Pasting two identifications of pulled-back flags preserves their ambient inclusion maps. -/
theorem BundleFlag.MatchesAlong.comp {V : S.Modules} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {m : ℕ} {U : BundleFlag ((pullback p).obj V) m} {W : BundleFlag ((pullback q).obj V) m}
    {H : BundleFlag ((pullback r).obj V) m} {f : X ⟶ Y} {g : Y ⟶ Z}
    {hf : f ≫ q = p} {hg : g ≫ r = q}
    (hU : U.MatchesAlong W f hf) (hW : W.MatchesAlong H g hg) :
    U.MatchesAlong H (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  intro j
  have h₁ : LineComparison (U.incl j) (W.incl j) f := ⟨hf, hU j⟩
  have h₂ : LineComparison (W.incl j) (H.incl j) g := ⟨hg, hW j⟩
  exact (lineComparison_comp h₁ h₂).choose_spec

/-- A test flag compared along a composite also matches the intermediate, pulled-back flag.
This cancels a comparison of universal inclusions, not a map of schemes. -/
theorem BundleFlag.MatchesAlong.of_comp {V : S.Modules} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {m : ℕ} {U : BundleFlag ((pullback p).obj V) m} {W : BundleFlag ((pullback q).obj V) m}
    {H : BundleFlag ((pullback r).obj V) m} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ q = p) {hg : g ≫ r = q} (hW : W.MatchesAlong H g hg)
    (hU : U.MatchesAlong H (f ≫ g) (by rw [Category.assoc, hg, hf])) : U.MatchesAlong W f hf := by
  intro j
  obtain ⟨b, hb⟩ := hW j
  obtain ⟨c, hc⟩ := hU j
  let hfg : (f ≫ g) ≫ r = p := by rw [Category.assoc, hg, hf]
  change b.hom ≫ (pullback g).map (H.incl j) ≫ (overPull g hg).hom.app V = W.incl j at hb
  change c.hom ≫ (pullback (f ≫ g)).map (H.incl j) ≫
    (overPull (f ≫ g) hfg).hom.app V = _ at hc
  let a := c ≪≫ ((pullbackComp f g).app (H.obj j)).symm ≪≫ (pullback f).mapIso b.symm
  refine ⟨a, ?_⟩
  change a.hom ≫ (pullback f).map (W.incl j) ≫ (overPull f hf).hom.app V = _
  rw [← hb]
  simp only [a, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Functor.map_comp, Iso.app_inv]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, (pullback f).map_id, Category.id_comp]
  change c.hom ≫ (pullbackComp f g).inv.app (H.obj j) ≫
    (pullback f).map ((pullback g).map (H.incl j)) ≫
    (pullback f).map ((overPull g hg).hom.app V) ≫ (overPull f hf).hom.app V = _
  rw [overPull_comp f g hf hg V]
  rw [show (pullback f).map ((pullback g).map (H.incl j)) ≫ _ ≫ _ = _ from
    (pullbackComp f g).hom.naturality_assoc (H.incl j) _]
  simpa only [Iso.inv_hom_id_app_assoc] using hc

/-- A two-summand incidence relation descends to a test flag matching the universal one.
The two test maps factor through the pulled-back base summand and the earlier flag member. -/
theorem BundleFlag.MatchesAlong.factor_sum {V B : S.Modules} {p : X ⟶ S} {q : Y ⟶ S}
    {m : ℕ} {U : BundleFlag ((pullback p).obj V) m} {W : BundleFlag ((pullback q).obj V) m}
    {f : X ⟶ Y} {hf : f ≫ q = p} (h : U.MatchesAlong W f hf) (b : B ⟶ V) (t : V ⟶ V)
    (j l : Fin (m + 1)) (a : W.obj j ⟶ (pullback q).obj B) (c : W.obj j ⟶ W.obj l)
    (hw : a ≫ (pullback q).map b + c ≫ W.incl l ≫ (pullback q).map t = W.incl j) :
    ∃ (a' : U.obj j ⟶ (pullback p).obj B) (c' : U.obj j ⟶ U.obj l),
      a' ≫ (pullback p).map b + c' ≫ U.incl l ≫ (pullback p).map t = U.incl j := by
  let e := overPull f hf
  obtain ⟨ej, hj⟩ := h j
  obtain ⟨el, hl⟩ := h l
  change ej.hom ≫ (pullback f).map (W.incl j) ≫ e.hom.app V = U.incl j at hj
  change el.hom ≫ (pullback f).map (W.incl l) ≫ e.hom.app V = U.incl l at hl
  refine ⟨ej.hom ≫ (pullback f).map a ≫ e.hom.app B,
    ej.hom ≫ (pullback f).map c ≫ el.inv, ?_⟩
  have hmap := congrArg (fun v => ej.hom ≫ (pullback f).map v ≫ e.hom.app V) hw
  rw [← hl, ← hj]
  simpa only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, Iso.inv_hom_id_assoc, ← e.hom.naturality, Functor.comp_map,
    Functor.map_comp] using hmap

/-- The incidence equations of an extraction schedule are stable under pullback of the flag. -/
theorem IsIncidenceFlag.of_matchesAlong {n m : ℕ} {A : ExtractionData n m} {hA : A.Valid}
    {E : S.Modules} {F : BundleFlag E (n - 1)} {p : X ⟶ S} {q : Y ⟶ S}
    {U : BundleFlag ((pullback p).obj (shiftBundle E m)) m}
    {W : BundleFlag ((pullback q).obj (shiftBundle E m)) m} {f : X ⟶ Y} {hf : f ≫ q = p}
    (hw : IsIncidenceFlag A hA F q W) (h : U.MatchesAlong W f hf) :
    IsIncidenceFlag A hA F p U := by
  intro j
  obtain ⟨a, c, hfac⟩ := hw j
  exact h.factor_sum _ _ _ _ a c hfac

/-- If two flags are identified over a test map, each of the successive quotient lines is
the pullback of the corresponding quotient. No flatness of the test map is necessary. -/
theorem BundleFlag.MatchesAlong.lineQuotients {V : S.Modules} {p : X ⟶ S} {q : Y ⟶ S}
    {m : ℕ} {U : BundleFlag ((pullback p).obj V) m} {W : BundleFlag ((pullback q).obj V) m}
    {f : X ⟶ Y} {hf : f ≫ q = p} (h : U.MatchesAlong W f hf)
    {L : Fin m → X.Modules} {M : Fin m → Y.Modules}
    (hL : IsLineQuotientFamily U L) (hM : IsLineQuotientFamily W M) (j : Fin m) :
    Nonempty (L j ≅ (pullback f).obj (M j)) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := hL j
  obtain ⟨b, hb, ⟨d⟩⟩ := hM j
  obtain ⟨e₀, h₀⟩ := h j.castSucc
  obtain ⟨e₁, h₁⟩ := h j.succ
  let t := (pullback f).map (W.incl j.succ) ≫ (overPull f hf).hom.app V
  have htop : e₁.hom ≫ t = U.incl j.succ := h₁
  have : Mono t := by
    rw [show t = e₁.inv ≫ U.incl j.succ by rw [← htop]; simp]
    have := U.mono j.succ
    infer_instance
  have w : a ≫ e₁.hom = e₀.hom ≫ (pullback f).map b := by
    apply (cancel_mono t).mp
    rw [Category.assoc, htop, ha, Category.assoc, ← h₀]
    dsimp only [t]
    rw [← Functor.map_comp_assoc, hb]
    rfl
  exact ⟨e.symm ≪≫ Limits.cokernel.mapIso _ _ e₀ e₁ w ≪≫
    (Limits.PreservesCokernel.iso (pullback f) b).symm ≪≫ (pullback f).mapIso d⟩

/-- Representations of the same incidence flag functor are uniquely isomorphic over the base
with their tautological inclusions, not just in bijection on geometric points. -/
theorem IsIncidenceFlagScheme.existsUnique_iso {n m : ℕ} {A : ExtractionData n m}
    {hA : A.Valid} {E : S.Modules} {F : BundleFlag E (n - 1)} {p : X ⟶ S} {q : Y ⟶ S}
    {U : BundleFlag ((pullback p).obj (shiftBundle E m)) m}
    {W : BundleFlag ((pullback q).obj (shiftBundle E m)) m}
    (hU : IsIncidenceFlagScheme A hA F p U) (hW : IsIncidenceFlagScheme A hA F q W) :
    ∃! e : X ≅ Y, ∃ he : e.hom ≫ q = p, U.MatchesAlong W e.hom he := by
  obtain ⟨f, ⟨hf, hfw⟩, unique⟩ := hW.2 X p U hU.1
  obtain ⟨g, ⟨hg, hgu⟩, -⟩ := hU.2 Y q W hW.1
  change U.MatchesAlong W f hf at hfw
  change W.MatchesAlong U g hg at hgu
  have hfg : f ≫ g = 𝟙 X := (hU.2 X p U hU.1).unique
    ⟨_, hfw.comp hgu⟩ ⟨_, U.matchesAlong_id⟩
  have hgf : g ≫ f = 𝟙 Y := (hW.2 Y q W hW.1).unique
    ⟨_, hgu.comp hfw⟩ ⟨_, W.matchesAlong_id⟩
  exact ⟨⟨f, g, hfg, hgf⟩, ⟨hf, hfw⟩, fun e h => Iso.ext (unique e.hom h)⟩

end TasepSchubert.Chow
