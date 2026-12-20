/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Data.Fin.Tuple.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.RankZero
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerRestriction
public import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
public import TasepSchubert.Bridge.ProjectiveBaseChange
public import TasepSchubert.Defs.Chow

/-!
# Truncating, extending and pulling back bundle flags

The ambient bundle is kept fixed when omitting or appending the last member of a flag.
Pullback preserves all its inclusions since their quotients are vector bundles.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Scheme.Modules
open CategoryTheory.Limits hiding pullback
open Stacks.Algebraization (pullbackObjFactorIso pullbackObjFactorIso_naturality)
open TasepSchubert.Bridge (FinLocFree hasRank_iff isVectorBundle_iff)

universe u

/-- A rank-zero object in the flag has a unique map to every bundle. -/
theorem isZero_of_hasRank_zero {X : Scheme.{u}} {Z : X.Modules} (hZ : HasRank Z 0) :
    IsZero Z :=
  let := (hasRank_iff _ _).mp hZ
  Stacks.Chow.isZero_of_isFiniteLocallyFreeOfRank_zero Z

/-- The empty flag with a chosen rank-zero presentation of its zero term. -/
def emptyBundleFlag {X : Scheme.{u}} {V Z : X.Modules} (hV : IsVectorBundle V) (hZ : HasRank Z 0) :
    BundleFlag V 0 where
  obj _ := Z
  incl _ := 0
  mono _ := (isZero_of_hasRank_zero hZ).mono _
  rank i := by simpa [Fin.eq_zero i] using hZ
  quotientBundle _ := (isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso cokernelZeroIsoTarget.symm
      (h := (isVectorBundle_iff _).mp hV))
  nested _ _ _ := ⟨𝟙 Z, by simp⟩

/-- The prefix of a flag uses the same ambient and omits only the last member. -/
def truncateBundleFlag {X : Scheme.{u}} {V : X.Modules} {r : ℕ} (W : BundleFlag V (r + 1)) :
    BundleFlag V r where
  obj i := W.obj i.castSucc
  incl i := W.incl i.castSucc
  mono i := W.mono i.castSucc
  rank i := W.rank i.castSucc
  quotientBundle i := W.quotientBundle i.castSucc
  nested i j hij := W.nested i.castSucc j.castSucc hij

/-- Transport the specified rank along a bundle isomorphism. -/
theorem hasRank_of_iso {X : Scheme.{u}} {V V' : X.Modules} (e : V ≅ V') {r : ℕ}
    (h : HasRank V r) : HasRank V' r :=
  (hasRank_iff _ _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e
    ((hasRank_iff _ _).mp h))

/-- A mono with locally free cokernel remains such after arbitrary base change. -/
theorem mono_and_vectorBundle_pullback {Y T : Scheme.{u}} (f : T ⟶ Y)
    {L V : Y.Modules} (j : L ⟶ V) (hm : Mono j) (hC : IsVectorBundle (cokernel j)) :
    Mono ((pullback f).map j) ∧ IsVectorBundle (cokernel ((pullback f).map j)) := by
  let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel j)
  have : FinLocFree S.X₃ := (isVectorBundle_iff _).mp hC
  have hT := shortExact_map_pullback_of_isFiniteLocallyFree f S hS
  let e : cokernel ((pullback f).map j) ≅ (pullback f).obj S.X₃ :=
    Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hT
  exact ⟨hT.mono_f, (isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e.symm
      (h := Bridge.finLocFree_pullback f S.X₃))⟩

/-- Pull a flag back and use a given comparison isomorphism for the ambient bundle. -/
def pullbackBundleFlag {Y T : Scheme.{u}} (f : T ⟶ Y) {V : Y.Modules} {V' : T.Modules}
    (e : (pullback f).obj V ≅ V') {r : ℕ} (W : BundleFlag V r) : BundleFlag V' r where
  obj i := (pullback f).obj (W.obj i)
  incl i := (pullback f).map (W.incl i) ≫ e.hom
  mono i := by
    have := (mono_and_vectorBundle_pullback f _ (W.mono i) (W.quotientBundle i)).1
    infer_instance
  rank i := Bridge.hasRank_pullback f (W.rank i)
  quotientBundle i := (isVectorBundle_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
      (cokernelCompIsIso e.hom ((pullback f).map (W.incl i))).symm
      (h := (isVectorBundle_iff _).mp
        (mono_and_vectorBundle_pullback f _ (W.mono i) (W.quotientBundle i)).2))
  nested i j hij := by
    obtain ⟨k, hk⟩ := W.nested i j hij
    exact ⟨(pullback f).map k, by rw [← Functor.map_comp_assoc, hk]⟩

/-- Append a last member to the flag via its ambient inclusion and a factorization of the
previous last inclusion. The ambient bundle does not change. -/
def snocBundleFlag {X : Scheme.{u}} {V D : X.Modules} {r : ℕ} (W : BundleFlag V r)
    (d : D ⟶ V) (hd : Mono d) (hr : HasRank D (r + 1))
    (hc : IsVectorBundle (cokernel d)) (a : W.obj (Fin.last r) ⟶ D)
    (ha : a ≫ d = W.incl (Fin.last r)) : BundleFlag V (r + 1) := by
  let obj : Fin (r + 2) → X.Modules := Fin.snoc W.obj D
  let old (i : Fin (r + 1)) : obj i.castSucc ≅ W.obj i := eqToIso (Fin.snoc_castSucc ..)
  let new : obj (Fin.last (r + 1)) ≅ D := eqToIso (Fin.snoc_last ..)
  let incl : ∀ i, obj i ⟶ V := Fin.lastCases (motive := fun i => obj i ⟶ V)
    (new.hom ≫ d) (fun i => (old i).hom ≫ W.incl i)
  refine ⟨obj, incl, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [incl, Fin.lastCases_last]
      infer_instance
    · simp only [incl, Fin.lastCases_castSucc]
      have := W.mono j
      infer_instance
  · intro i
    exact Fin.lastCases (hasRank_of_iso new.symm hr) (fun j =>
      hasRank_of_iso (old j).symm (W.rank j)) i
  · have hpre {A B : X.Modules} (e : A ≅ B) (f : B ⟶ V)
        (h : IsVectorBundle (cokernel f)) : IsVectorBundle (cokernel (e.hom ≫ f)) :=
      (isVectorBundle_iff _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
        (cokernelEpiComp f e.hom).symm (h := (isVectorBundle_iff _).mp h))
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show incl (Fin.last (r + 1)) = new.hom ≫ d by simp [incl]]
      exact hpre new d hc
    · rw [show incl j.castSucc = (old j).hom ≫ W.incl j by simp [incl]]
      exact hpre (old j) (W.incl j) (W.quotientBundle j)
  · intro i j
    revert i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro i
      refine Fin.lastCases (fun _ => ⟨𝟙 _, Category.id_comp _⟩) (fun i _ => ?_) i
      obtain ⟨k, hk⟩ := W.nested i (Fin.last r) (Fin.le_last i)
      refine ⟨(old i).hom ≫ k ≫ a ≫ new.inv, ?_⟩
      simp only [incl, Fin.lastCases_castSucc, Fin.lastCases_last, Category.assoc,
        Iso.inv_hom_id_assoc, ha, hk]
    · intro i
      refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
      · exact (not_le_of_gt (Fin.castSucc_lt_last j) h).elim
      · obtain ⟨k, hk⟩ := W.nested i j h
        refine ⟨(old i).hom ≫ k ≫ (old j).inv, ?_⟩
        simp only [incl, Fin.lastCases_castSucc, Category.assoc, Iso.inv_hom_id_assoc, hk]

section Snoc

variable {X : Scheme.{u}} {V D : X.Modules} {r : ℕ} (W : BundleFlag V r)
    (d : D ⟶ V) (hd : Mono d) (hr : HasRank D (r + 1))
    (hc : IsVectorBundle (cokernel d)) (a : W.obj (Fin.last r) ⟶ D)
    (ha : a ≫ d = W.incl (Fin.last r))

/-- The old flag members identify with the corresponding terms of its extension. -/
def snocBundleFlagOldIso (i : Fin (r + 1)) :
    (snocBundleFlag W d hd hr hc a ha).obj i.castSucc ≅ W.obj i :=
  eqToIso (by
    change (Fin.snoc W.obj D : Fin (r + 2) → X.Modules) i.castSucc = W.obj i
    exact Fin.snoc_castSucc ..)

/-- The new member identifies with the object used in the extension. -/
def snocBundleFlagNewIso : (snocBundleFlag W d hd hr hc a ha).obj (Fin.last (r + 1)) ≅ D :=
  eqToIso (by
    change (Fin.snoc W.obj D : Fin (r + 2) → X.Modules) (Fin.last (r + 1)) = D
    exact Fin.snoc_last ..)

/-- Extending a flag does not change any old inclusion. -/
theorem snocBundleFlag_incl_castSucc (i : Fin (r + 1)) :
    (snocBundleFlag W d hd hr hc a ha).incl i.castSucc =
      (snocBundleFlagOldIso W d hd hr hc a ha i).hom ≫ W.incl i := by
  simp only [snocBundleFlag, Fin.lastCases_castSucc, snocBundleFlagOldIso]

/-- The last inclusion of the extension is the specified new inclusion. -/
theorem snocBundleFlag_incl_last : (snocBundleFlag W d hd hr hc a ha).incl (Fin.last (r + 1)) =
    (snocBundleFlagNewIso W d hd hr hc a ha).hom ≫ d := by
  simp only [snocBundleFlag, Fin.lastCases_last, snocBundleFlagNewIso]

end Snoc

section Lift

/-- A morphism over the base which pulls back each flag member, compatibly with its inclusion. -/
def IsBundleFlagLift {S Y T : Scheme.{u}} {V : S.Modules} {r : ℕ} {p : Y ⟶ S} {f : T ⟶ S}
    (W : BundleFlag ((pullback p).obj V) r) (U : BundleFlag ((pullback f).obj V) r)
    (g : T ⟶ Y) : Prop :=
  ∃ h : g ≫ p = f, ∀ i, ∃ e : U.obj i ≅ (pullback g).obj (W.obj i),
    e.hom ≫ (pullback g).map (W.incl i) ≫ (pullbackObjFactorIso V g h).hom = U.incl i

/-- Pulling back the flag along the classifying map gives a lift. -/
theorem isBundleFlagLift_pullbackBundleFlag {S Y T : Scheme.{u}} {V : S.Modules} {r : ℕ}
    {p : Y ⟶ S} {f : T ⟶ S} (W : BundleFlag ((pullback p).obj V) r)
    (g : T ⟶ Y) (h : g ≫ p = f) :
    IsBundleFlagLift W (pullbackBundleFlag g (pullbackObjFactorIso V g h) W) g :=
  ⟨h, fun _ => ⟨Iso.refl _, Category.id_comp _⟩⟩

/-- Composition of classifying maps preserves the comparison of their universal flags. -/
theorem IsBundleFlagLift.comp {S Y P T : Scheme.{u}} {V : S.Modules} {r : ℕ}
    {p : Y ⟶ S} {q : P ⟶ S} {f : T ⟶ S} {g : T ⟶ P} {k : P ⟶ Y}
    {W : BundleFlag ((pullback p).obj V) r} {U : BundleFlag ((pullback q).obj V) r}
    {M : BundleFlag ((pullback f).obj V) r} (hg : IsBundleFlagLift U M g)
    (hk : IsBundleFlagLift W U k) : IsBundleFlagLift W M (g ≫ k) := by
  obtain ⟨hg, hg'⟩ := hg
  obtain ⟨hk, hk'⟩ := hk
  have h : (g ≫ k) ≫ p = f := by rw [Category.assoc, hk, hg]
  refine ⟨h, fun i => ?_⟩
  obtain ⟨e, he⟩ := hg' i
  obtain ⟨d, hd⟩ := hk' i
  refine ⟨e ≪≫ (pullback g).mapIso d ≪≫ (pullbackComp g k).app (W.obj i), ?_⟩
  have hcoh := pullbackObjFactorIso_naturality V p g (rfl : g ≫ k = g ≫ k) h hk hg
  have hcomp (A : Y.Modules) : (pullbackObjFactorIso A g (rfl : g ≫ k = g ≫ k)).hom =
      (pullbackComp g k).hom.app A := by
    simp [pullbackObjFactorIso, Stacks.Algebraization.pullbackFactorIso, pullbackCongr]
  rw [hcomp] at hcoh
  rw [← he, ← hd]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← (pullbackComp g k).hom.naturality_assoc (W.incl i), ← hcoh]
  rfl

/-- If the two flags compare to the same old flag over a composite, cancel the older
comparison to identify the test flag with the pullback from the intermediate stage. -/
theorem IsBundleFlagLift.cancel_right {S Y P T : Scheme.{u}} {V : S.Modules} {r : ℕ}
    {p : Y ⟶ S} {q : P ⟶ S} {f : T ⟶ S} {g : T ⟶ P} {k : P ⟶ Y}
    {W : BundleFlag ((pullback p).obj V) r} {U : BundleFlag ((pullback q).obj V) r}
    {M : BundleFlag ((pullback f).obj V) r} (hcomp : IsBundleFlagLift W M (g ≫ k))
    (hk : IsBundleFlagLift W U k) : IsBundleFlagLift U M g := by
  obtain ⟨h, hcomp⟩ := hcomp
  obtain ⟨hk, hk'⟩ := hk
  have hg : g ≫ q = f := by rw [← hk, ← Category.assoc, h]
  refine ⟨hg, fun i => ?_⟩
  obtain ⟨e, he⟩ := hcomp i
  obtain ⟨d, hd⟩ := hk' i
  let t := (pullback g).mapIso d ≪≫ (pullbackComp g k).app (W.obj i)
  have hc := pullbackObjFactorIso_naturality V p g (rfl : g ≫ k = g ≫ k) h hk hg
  have heq (A : Y.Modules) : (pullbackObjFactorIso A g (rfl : g ≫ k = g ≫ k)).hom =
      (pullbackComp g k).hom.app A := by
    simp [pullbackObjFactorIso, Stacks.Algebraization.pullbackFactorIso, pullbackCongr]
  rw [heq] at hc
  have key : t.hom ≫ (pullback (g ≫ k)).map (W.incl i) ≫
      (pullbackObjFactorIso V (g ≫ k) h).hom =
      (pullback g).map (U.incl i) ≫ (pullbackObjFactorIso V g hg).hom := by
    rw [← hd]
    simp only [t, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
    rw [← (pullbackComp g k).hom.naturality_assoc (W.incl i), ← hc]
    rfl
  refine ⟨e ≪≫ t.symm, ?_⟩
  rw [← key, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, he]

end Lift

end TasepSchubert.Tower
