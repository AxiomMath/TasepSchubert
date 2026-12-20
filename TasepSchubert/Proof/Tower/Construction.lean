/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CokernelComp
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
public import StacksFrontier.AlgebraicGeometry.FlagTower.Tower
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerRestriction
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeReflexive
public import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
public import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import TasepSchubert.Bridge.ProjectiveBaseChange
public import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Defs.Chow
public import TasepSchubert.Proof.Tower.QuotientSquare

/-!
# Building the incidence tower

Each step of the incidence construction takes a line in the quotient of the new bound by the
last step of the old flag. Its inverse image in that bound is the next member of the flag.
Projectivizing the dual of the quotient gives the one-step Stacks tower for this choice.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Algebraization (pullbackObjFactorIso)
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.Chow (bundle bundleProj)
open TasepSchubert.Bridge (FinLocFree finLocFree_of_rank hasRank_iff isVectorBundle_iff)

universe u

/-- The morphisms into the one-step tower over `f`, expressed using the bundle projection,
classify one-step quotient flags. -/
def towerOneEquiv {X T : Scheme.{u}} (Q : X.Modules) [FinLocFree Q] (f : T ⟶ X) :
    {g : T ⟶ (Stacks.FlagTower.tower 1 Q).1 // g ≫ bundleProj Q = f} ≃
      Stacks.FlagTower.Flag ((Scheme.Modules.pullback f).obj Q) 1 :=
  (Equiv.subtypeEquivRight (fun (g : T ⟶ bundle Q) => by
    change (g ≫ bundleProj Q = f) ↔ (g ≫ (𝟙 (bundle Q) ≫ bundleProj Q) = f)
    rw [Category.id_comp])).trans (Stacks.FlagTower.towerEquiv 1 Q f)

/-- A positive-rank bundle of line choices is represented by the one-step quotient tower
of its dual. The projection is written as the projective-bundle projection. -/
theorem isProjectiveBundleOfLines_towerOne {X : Scheme.{u}} (Q : X.Modules)
    [FinLocFree Q] [FinLocFree (dualSheaf Q)] :
    Chow.IsProjectiveBundleOfLines
      (bundleProj (dualSheaf Q) : (Stacks.FlagTower.tower 1 (dualSheaf Q)).1 ⟶ X)
      Q (Bridge.lineIncl Q) :=
  Bridge.isProjectiveBundleOfLines_lineIncl Q

/-- The line in the quotient associated to a nested pair of inclusions. -/
def quotientLine {X : Scheme.{u}} {A D B : X.Modules} (a : A ⟶ D) (d : D ⟶ B) :
    cokernel a ⟶ cokernel (a ≫ d) :=
  cokernel.map a (a ≫ d) (𝟙 A) d (by simp)

/-- Taking inverse image of the quotient of a flag extension recovers the extension. -/
theorem isPullback_quotientLine {X : Scheme.{u}} {A D B : X.Modules}
    (a : A ⟶ D) [Mono a] (d : D ⟶ B) [Mono d] :
    IsPullback (cokernel.π a) d (quotientLine a d) (cokernel.π (a ≫ d)) :=
  (quotient_extension_square a d).2

private theorem hasRank_cokernel_of_mono {X : Scheme.{u}} {A D : X.Modules}
    (a : A ⟶ D) [Mono a] {r s : ℕ} (ha : Chow.HasRank A r) (hd : Chow.HasRank D s)
    (hc : Chow.IsVectorBundle (cokernel a)) : Chow.HasRank (cokernel a) (s - r) := by
  let S := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  have hA : Bridge.FinLocFreeOfRank S.X₁ r := (hasRank_iff _ _).mp ha
  have hD : Bridge.FinLocFreeOfRank S.X₂ s := (hasRank_iff _ _).mp hd
  have hC : FinLocFree S.X₃ := (isVectorBundle_iff _).mp hc
  have hAlf := finLocFree_of_rank hA
  have hDlf := finLocFree_of_rank hD
  obtain ⟨w, hdual⟩ := exists_dualSheaf_shortExact a (cokernel.π a) (cokernel.condition a)
    inferInstance inferInstance hS.exact
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree (hM := hAlf) _)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree (hM := hDlf) _)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree (hM := hC) _)
  have hCd := isFiniteLocallyFree_dualSheaf _ hC
  have hrCd := Stacks.Conormal.isFiniteLocallyFreeOfRank_X₁_of_shortExact _ hdual s r hCd
    (isFiniteLocallyFreeOfRank_dualSheaf _ s hD) (isFiniteLocallyFreeOfRank_dualSheaf _ r hA)
  have := isIso_toDoubleDual_of_isFiniteLocallyFree (cokernel a)
  exact (hasRank_iff _ _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (asIso (toDoubleDual (cokernel a))).symm
    (isFiniteLocallyFreeOfRank_dualSheaf _ _ hrCd))

/-- When the successive ranks differ by one, taking the quotient gives a line subbundle. -/
theorem isLineSubbundle_quotientLine {X : Scheme.{u}} {A D B : X.Modules}
    (a : A ⟶ D) [Mono a] (d : D ⟶ B) [Mono d] {r : ℕ}
    (ha : Chow.HasRank A r) (hd : Chow.HasRank D (r + 1))
    (hc : Chow.IsVectorBundle (cokernel a)) (hb : Chow.IsVectorBundle (cokernel d)) :
    Chow.IsLineSubbundle (quotientLine a d) := by
  have hS := Stacks.Chow.GenuineChern.shortExact_cokernelCompSequence a d
  have e : cokernel (quotientLine a d) ≅ cokernel d :=
    Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hS
  have hr := hasRank_cokernel_of_mono a ha hd hc
  rw [Nat.add_sub_cancel_left] at hr
  exact ⟨(quotient_extension_square a d).1, hr, (isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e.symm
      (h := (isVectorBundle_iff _).mp hb))⟩

/-- The inclusion into the bound obtained by pulling the line back under the quotient map. -/
abbrev inverseImageLine {X : Scheme.{u}} {L B Q : X.Modules} (q : B ⟶ Q) (j : L ⟶ Q) :
    pullback j q ⟶ B := pullback.snd j q

/-- The inverse image inclusion is annihilated by the quotient by the line. -/
theorem inverseImageLine_zero {X : Scheme.{u}} {L B Q : X.Modules}
    (q : B ⟶ Q) (j : L ⟶ Q) : inverseImageLine q j ≫ (q ≫ cokernel.π j) = 0 := by
  rw [inverseImageLine, ← Category.assoc, ← pullback.condition, Category.assoc,
    cokernel.condition, comp_zero]

/-- The inverse image of a line is the kernel of the composite quotient by that line. -/
def isKernel_inverseImageLine {X : Scheme.{u}} {L B Q : X.Modules}
    (q : B ⟶ Q) (j : L ⟶ Q) [Mono j] :
    IsLimit (KernelFork.ofι (inverseImageLine q j) (inverseImageLine_zero q j)) := by
  apply KernelFork.IsLimit.ofι'
  intro M k hk
  let w := KernelFork.IsLimit.lift' (ShortComplex.exact_cokernel j).fIsKernel (k ≫ q)
    (by simpa only [Category.assoc] using hk)
  refine ⟨pullback.lift w.val k w.property, ?_⟩
  exact pullback.lift_snd _ _ _

/-- The two ways of forming the quotient by a line agree on the level of sheaves. -/
def cokernelInverseImageLineIso {X : Scheme.{u}} {L B Q : X.Modules}
    (q : B ⟶ Q) [Epi q] (j : L ⟶ Q) [Mono j] :
    cokernel (inverseImageLine q j) ≅ cokernel j :=
  colimit.isoColimitCocone ⟨_, Abelian.epiIsCokernelOfKernel _ (isKernel_inverseImageLine q j)⟩

/-- The inverse image fits into the extension of the old flag step by the chosen line. -/
theorem shortExact_inverseImageLine {X : Scheme.{u}} {A B Q L : X.Modules}
    (a : A ⟶ B) (q : B ⟶ Q) (w : a ≫ q = 0)
    (h : (ShortComplex.mk a q w).ShortExact) (j : L ⟶ Q) :
    ((ShortComplex.mk a q w).pull j).ShortExact := h.pull j

/-- If both inclusions in a nested pair have locally free quotients in the ambient bundle,
the smaller one also has locally free quotient in the larger one. -/
theorem isVectorBundle_cokernel_of_comp {X : Scheme.{u}} {A B V : X.Modules}
    (a : A ⟶ B) [Mono a] (b : B ⟶ V) [Mono b]
    (h₁ : Chow.IsVectorBundle (cokernel (a ≫ b))) (h₂ : Chow.IsVectorBundle (cokernel b)) :
    Chow.IsVectorBundle (cokernel a) :=
  (isVectorBundle_iff _).mpr (Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact _
    (Stacks.Chow.GenuineChern.shortExact_cokernelCompSequence a b)
    ((isVectorBundle_iff _).mp h₁) ((isVectorBundle_iff _).mp h₂))

/-- If both inclusions have locally free quotients, so does their composite. -/
theorem isVectorBundle_cokernel_comp {X : Scheme.{u}} {A B V : X.Modules}
    (a : A ⟶ B) [Mono a] (b : B ⟶ V) [Mono b]
    (h₁ : Chow.IsVectorBundle (cokernel a)) (h₂ : Chow.IsVectorBundle (cokernel b)) :
    Chow.IsVectorBundle (cokernel (a ≫ b)) :=
  (isVectorBundle_iff _).mpr (Stacks.FiniteLocallyFree.isFiniteLocallyFree_of_shortExact _
    (Stacks.Chow.GenuineChern.shortExact_cokernelCompSequence a b)
    ((isVectorBundle_iff _).mp h₁) ((isVectorBundle_iff _).mp h₂))

/-- The inverse image of a line adds one to the rank of the old bundle. -/
theorem hasRank_inverseImageLine {X : Scheme.{u}} {A B Q L : X.Modules}
    (a : A ⟶ B) (q : B ⟶ Q) (w : a ≫ q = 0)
    (h : (ShortComplex.mk a q w).ShortExact) (j : L ⟶ Q) {r : ℕ}
    (ha : Chow.HasRank A r) (hj : Chow.IsLineSubbundle j) :
    Chow.HasRank (pullback j q) (r + 1) :=
  (hasRank_iff _ _).mpr (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact _
    (shortExact_inverseImageLine a q w h j) r 1
    ((hasRank_iff _ _).mp ha) ((hasRank_iff _ _).mp hj.2.1))

/-- The inverse image of a line subbundle in a quotient has locally free quotient. -/
theorem isVectorBundle_cokernel_inverseImageLine {X : Scheme.{u}} {L B Q : X.Modules}
    (q : B ⟶ Q) [Epi q] (j : L ⟶ Q) (hj : Chow.IsLineSubbundle j) :
    Chow.IsVectorBundle (cokernel (inverseImageLine q j)) := by
  have := hj.1
  exact (isVectorBundle_iff _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
    (cokernelInverseImageLineIso q j).symm (h := (isVectorBundle_iff _).mp hj.2.2))

section Compare

/-- Replacing the cokernel by an isomorphic quotient preserves the inverse-image square. -/
theorem isPullback_quotientLine_of_shortExact {X : Scheme.{u}} {A D B Q : X.Modules}
    (a : A ⟶ D) [Mono a] (d : D ⟶ B) [Mono d] (q : B ⟶ Q) (w : (a ≫ d) ≫ q = 0)
    (h : (ShortComplex.mk (a ≫ d) q w).ShortExact) :
    IsPullback (cokernel.π a) d
      (quotientLine a d ≫ (Stacks.Chow.GenuineChern.cokernelIsoOfShortExact h).hom) q := by
  let e := Stacks.Chow.GenuineChern.cokernelIsoOfShortExact h
  refine (isPullback_quotientLine a d).of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.symm (by simp) (by simp) (by simp [e]) ?_
  simp [e]

/-- A square of two kernels with the same quotient is a pullback. -/
private theorem isPullback_of_kernels {X : Scheme.{u}} {D L B Q C : X.Modules}
    {t : D ⟶ L} {d : D ⟶ B} {j : L ⟶ Q} [Mono j] {q : B ⟶ Q} {c : Q ⟶ C}
    (h : t ≫ j = d ≫ q) (wD : d ≫ (q ≫ c) = 0) (wL : j ≫ c = 0)
    (hD : IsLimit (KernelFork.ofι d wD)) : IsPullback t d j q := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk t d h) ?_
  have hd : Mono d := mono_of_isLimit_fork hD
  let lift (s : PullbackCone j q) : {l : s.pt ⟶ D // l ≫ d = s.snd} :=
    KernelFork.IsLimit.lift' hD s.snd (by rw [← Category.assoc, ← s.condition,
      Category.assoc, wL, comp_zero])
  refine PullbackCone.IsLimit.mk _ (fun s => (lift s).val) (fun s => ?_)
    (fun s => (lift s).property) (fun s m _ hm => ?_)
  · apply (cancel_mono j).mp
    simp only [Category.assoc, h, ← Category.assoc (lift s).val d q, (lift s).property,
      s.condition]
  · exact (cancel_mono d).mp (hm.trans (lift s).property.symm)

/-- The inverse-image square of a line is preserved by arbitrary base change. The proof uses
exactness of the two kernel sequences with locally free quotient, not flatness of the test map. -/
theorem isPullback_map_inverseImageLine {X T : Scheme.{u}} (f : T ⟶ X)
    {L B Q : X.Modules} (q : B ⟶ Q) [Epi q] (j : L ⟶ Q) (hj : Chow.IsLineSubbundle j) :
    IsPullback ((Scheme.Modules.pullback f).map (pullback.fst j q))
      ((Scheme.Modules.pullback f).map (inverseImageLine q j))
      ((Scheme.Modules.pullback f).map j) ((Scheme.Modules.pullback f).map q) := by
  let F := Scheme.Modules.pullback f
  have := hj.1
  have : FinLocFree (cokernel j) := (isVectorBundle_iff _).mp hj.2.2
  let S₁ := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  let S₂ := ShortComplex.mk (inverseImageLine q j) (q ≫ cokernel.π j)
    (inverseImageLine_zero q j)
  have h₁ : S₁.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel j)
  have h₂ : S₂.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S₂ (isKernel_inverseImageLine q j) }
  have h₁' := Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree f S₁ h₁
  have h₂' := Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree f S₂ h₂
  have : Mono (F.map j) := h₁'.mono_f
  have wL : F.map j ≫ F.map (cokernel.π j) = 0 := (S₁.map F).zero
  have wD : F.map (inverseImageLine q j) ≫ (F.map q ≫ F.map (cokernel.π j)) = 0 := by
    rw [← Functor.map_comp]
    exact (S₂.map F).zero
  apply isPullback_of_kernels (c := F.map (cokernel.π j)) (wD := wD) (wL := wL)
  · rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  · have hmono : Mono (S₂.map F).f := h₂'.mono_f
    have k := h₂'.exact.fIsKernel
    have aux {z : F.obj B ⟶ F.obj (cokernel j)}
        (h : F.map (q ≫ cokernel.π j) = z) (w : F.map (inverseImageLine q j) ≫ z = 0) :
        IsLimit (KernelFork.ofι (F.map (inverseImageLine q j)) w) := by
      subst z
      exact k
    exact aux (F.map_comp _ _) wD

/-- Identifying the line inclusions in a quotient identifies their inverse images. -/
theorem exists_iso_inverseImages {X : Scheme.{u}} {D D' L L' B Q : X.Modules}
    {t : D ⟶ L} {d : D ⟶ B} {t' : D' ⟶ L'} {d' : D' ⟶ B}
    {j : L ⟶ Q} {j' : L' ⟶ Q} {q : B ⟶ Q}
    (sq : IsPullback t d j q) (sq' : IsPullback t' d' j' q)
    (e : L ≅ L') (he : e.hom ≫ j' = j) : ∃ E : D ≅ D', E.hom ≫ d' = d := by
  have h : IsPullback (t ≫ e.hom) d j' q :=
    sq.of_iso' (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa using e.inv_comp_eq.mpr he.symm) (by simp)
  exact ⟨h.isoIsPullback _ _ sq', h.isoIsPullback_hom_snd _ _ sq'⟩

/-- Inverse images determine the line in the quotient: it is the image of the inverse-image
inclusion composed with the quotient epimorphism. -/
theorem exists_iso_lines_of_inverseImages {X : Scheme.{u}} {D D' L L' B Q : X.Modules}
    {t : D ⟶ L} {d : D ⟶ B} {t' : D' ⟶ L'} {d' : D' ⟶ B}
    {j : L ⟶ Q} [Mono j] {j' : L' ⟶ Q} [Mono j'] {q : B ⟶ Q} [Epi q]
    (sq : IsPullback t d j q) (sq' : IsPullback t' d' j' q)
    (e : D ≅ D') (he : e.hom ≫ d' = d) : ∃ E : L ≅ L', E.hom ≫ j' = j := by
  have hepi {K M : X.Modules} {t₀ : K ⟶ M} {d₀ : K ⟶ B} {i : M ⟶ Q}
      (s : IsPullback t₀ d₀ i q) : Epi t₀ := by
    rw [← s.isoPullback_hom_fst]
    have := Abelian.epi_pullback_of_epi_g (f := i) (g := q)
    infer_instance
  have : Epi t := hepi sq
  have : Epi t' := hepi sq'
  have : StrongEpi t := StrongEpiCategory.strongEpi_of_epi t
  have : StrongEpi (e.hom ≫ t') := StrongEpiCategory.strongEpi_of_epi _
  have wβ : (e.hom ≫ t') ≫ j' = d ≫ q := by
    rw [Category.assoc, sq'.w, ← Category.assoc, he]
  let α := image.isoStrongEpiMono t j sq.w
  let β := image.isoStrongEpiMono (e.hom ≫ t') j' wβ
  refine ⟨α ≪≫ β.symm, ?_⟩
  have hα : α.hom ≫ image.ι (d ≫ q) = j := image.isoStrongEpiMono_hom_comp_ι t j sq.w
  have hβ : β.hom ≫ image.ι (d ≫ q) = j' := image.isoStrongEpiMono_hom_comp_ι _ j' wβ
  rw [← hβ, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, hα]

end Compare

section Step

local notation "pb" => Scheme.Modules.pullback

variable {Y P T : Scheme.{u}} {B Q : Y.Modules} {L : P.Modules} (p : P ⟶ Y)
  (q : B ⟶ Q) [Epi q] (j : L ⟶ (pb p).obj Q)

/-- The pulled back last inclusion, in the test scheme's pullback of the bound. -/
abbrev inverseImageLineAlong (g : T ⟶ Y) (k : T ⟶ P) (h : k ≫ p = g) :
    (pb k).obj (pullback j ((pb p).map q)) ⟶ (pb g).obj B :=
  (pb k).map (inverseImageLine ((pb p).map q) j) ≫ (pullbackObjFactorIso B k h).hom

/-- The pulled back tautological line, in the test scheme's pullback of the quotient. -/
abbrev towerLineAlong (g : T ⟶ Y) (k : T ⟶ P) (h : k ≫ p = g) :
    (pb k).obj L ⟶ (pb g).obj Q :=
  (pb k).map j ≫ (pullbackObjFactorIso Q k h).hom

/-- Naturality of the inverse-image square for the new flag member on a test scheme. -/
theorem isPullback_inverseImageLineAlong (hj : Chow.IsLineSubbundle j)
    (g : T ⟶ Y) (k : T ⟶ P) (h : k ≫ p = g) :
    IsPullback ((pb k).map (pullback.fst j ((pb p).map q)))
      (inverseImageLineAlong p q j g k h) (towerLineAlong p j g k h) ((pb g).map q) := by
  have : Epi ((pb p).map q) := Functor.map_epi _ _
  refine (isPullback_map_inverseImageLine k ((pb p).map q) j hj).of_iso'
    (Iso.refl _) (Iso.refl _) (pullbackObjFactorIso B k h).symm
    (pullbackObjFactorIso Q k h).symm (by simp) (by simp) (by simp) ?_
  change (pullbackObjFactorIso B k h).inv ≫ (pb k).map ((pb p).map q) =
    (pb g).map q ≫ (pullbackObjFactorIso Q k h).inv
  exact (Stacks.Algebraization.pullbackFactorIso p k g h).inv.naturality q |>.symm

/-- The old bound and its quotient determine a unique next classifying map over the previous
stage, given the inverse image of a line. This is the universal property of the projective
bundle written in terms of the new flag member rather than its quotient line. -/
theorem existsUnique_lift_inverseImageLine (hp : Chow.IsProjectiveBundleOfLines p Q j)
    (g : T ⟶ Y) {D M : T.Modules}
    (t : D ⟶ M) (d : D ⟶ (pb g).obj B) (i : M ⟶ (pb g).obj Q)
    (hi : Chow.IsLineSubbundle i) (sq : IsPullback t d i ((pb g).map q)) :
    ∃! k : T ⟶ P, ∃ (h : k ≫ p = g) (e : D ≅ (pb k).obj (pullback j ((pb p).map q))),
      e.hom ≫ inverseImageLineAlong p q j g k h = d := by
  obtain ⟨k, ⟨hk, e, he⟩, huniq⟩ := hp.2.2 T g M i hi
  have hki : e.hom ≫ towerLineAlong p j g k hk = i := he
  obtain ⟨E, hE⟩ := exists_iso_inverseImages sq
    (isPullback_inverseImageLineAlong p q j hp.2.1 g k hk) e hki
  refine ⟨k, ⟨hk, E, hE⟩, fun k' ⟨hk', E', hE'⟩ => ?_⟩
  have := hi.1
  have : Mono (towerLineAlong p j g k' hk') :=
    (Bridge.isLineSubbundle_comp_iso (Bridge.isLineSubbundle_pullback k' hp.2.1)
      (pullbackObjFactorIso Q k' hk')).1
  have : Epi ((pb g).map q) := Functor.map_epi _ _
  obtain ⟨e', he'⟩ := exists_iso_lines_of_inverseImages sq
    (isPullback_inverseImageLineAlong p q j hp.2.1 g k' hk') E' hE'
  exact huniq _ ⟨hk', e', he'⟩

end Step

end TasepSchubert.Tower
