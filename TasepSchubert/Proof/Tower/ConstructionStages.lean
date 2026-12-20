/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerRestriction
public import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
public import TasepSchubert.Proof.Tower.Construction
public import TasepSchubert.Proof.Tower.ConstructionFlags

/-!
# The universal flag after a projective step

Pull back the prefix and adjoin the inverse image of the tautological line. The quotient
of the new last member by the previous last member is the tautological line itself.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow
open CategoryTheory.Limits
open Stacks.Algebraization (pullbackObjFactorIso pullbackObjFactorIso_naturality)
open Stacks.Chow.GenuineChern (cokernelIsoOfShortExact)

universe u

local notation "pb" => Scheme.Modules.pullback

section Step

variable {S Y P : Scheme.{u}} {V : S.Modules} {B : Y.Modules} {L : P.Modules}
  {v : Y ⟶ S} {r : ℕ} (W : BundleFlag ((pb v).obj V) r)
  (p : P ⟶ Y) (a : W.obj (Fin.last r) ⟶ B) [Mono a]
  (b : B ⟶ (pb v).obj V) [Mono b]
  (j : L ⟶ (pb p).obj (cokernel a))

/-- The new ambient inclusion before inserting the last member into the flag. -/
abbrev stepLastIncl : pullback j ((pb p).map (cokernel.π a)) ⟶ (pb (p ≫ v)).obj V :=
  inverseImageLine ((pb p).map (cokernel.π a)) j ≫ (pb p).map b ≫
    (Scheme.Modules.pullbackComp p v).hom.app V

/-- The extended flag comes with identifications of its prefix and its last member, and
its last successive quotient is the chosen line. -/
structure IsStepFlag (U : BundleFlag ((pb (p ≫ v)).obj V) (r + 1)) : Prop where
  prefix_lift : IsBundleFlagLift W (truncateBundleFlag U) p
  last_iso : ∃ e : U.obj (Fin.last (r + 1)) ≅ pullback j ((pb p).map (cokernel.π a)),
    e.hom ≫ stepLastIncl W p a b j = U.incl (Fin.last (r + 1))
  last_quotient : ∃ k : U.obj (Fin.last r).castSucc ⟶ U.obj (Fin.last (r + 1)),
    k ≫ U.incl (Fin.last (r + 1)) = U.incl (Fin.last r).castSucc ∧
    Nonempty (cokernel k ≅ L)

/-- The actual pulled-back flag extended by the inverse image of the tautological line. -/
theorem exists_stepFlag (h : a ≫ b = W.incl (Fin.last r))
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b))
    (hj : IsLineSubbundle j) :
    ∃ U : BundleFlag ((pb (p ≫ v)).obj V) (r + 1), IsStepFlag W p a b j U := by
  let e := (Scheme.Modules.pullbackComp p v).app V
  let W' := pullbackBundleFlag p e W
  let q := (pb p).map (cokernel.π a)
  let a' := (pb p).map a
  let S₀ := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hS₀ : S₀.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  have : Bridge.FinLocFree S₀.X₃ := (Bridge.isVectorBundle_iff _).mp ha
  have hS := Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree p S₀ hS₀
  let S' := (S₀.map (pb p)).pull j
  have hS' : S'.ShortExact := hS.pull j
  let d := stepLastIncl W p a b j
  have := hj.1
  have : Epi q := hS.epi_g
  have bd := mono_and_vectorBundle_pullback p b inferInstance hb
  have : Mono ((pb p).map b) := bd.1
  have hmono : Mono d := by
    have h₁ : Mono (pullback.snd j q) := inferInstance
    have h₂ : Mono e.hom := inferInstance
    change Mono (pullback.snd j q ≫ (pb p).map b ≫ e.hom)
    exact mono_comp _ _
  have hrank : HasRank (pullback j q) (r + 1) :=
    hasRank_inverseImageLine a' q (S₀.map (pb p)).zero hS j (W'.rank (Fin.last r)) hj
  have hc : IsVectorBundle (cokernel d) := by
    let i := inverseImageLine q j
    have h₁ := isVectorBundle_cokernel_comp i ((pb p).map b)
      (isVectorBundle_cokernel_inverseImageLine q j hj) bd.2
    exact (Bridge.isVectorBundle_iff _).mpr
      (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
        (cokernelCompIsIso e.hom (i ≫ (pb p).map b)).symm
        (h := (Bridge.isVectorBundle_iff _).mp h₁))
  have w : S'.f ≫ d = W'.incl (Fin.last r) := by
    have hz : a' ≫ q = 0 := (S₀.map (pb p)).zero
    let u : (pb p).obj (W.obj (Fin.last r)) ⟶ pullback j q :=
      pullback.lift 0 a' (by rw [zero_comp, hz])
    change u ≫ pullback.snd j q ≫ (pb p).map b ≫ e.hom = (pb p).map (W.incl _) ≫ e.hom
    have hu : u ≫ pullback.snd j q = a' := pullback.lift_snd _ _ _
    have ham : a' ≫ (pb p).map b = (pb p).map (W.incl _) := by
      change (pb p).map a ≫ (pb p).map b = _
      rw [← Functor.map_comp, h]
    rw [← Category.assoc u, hu, ← Category.assoc a', ham]
  let U := snocBundleFlag W' d hmono hrank hc S'.f w
  let old := snocBundleFlagOldIso W' d hmono hrank hc S'.f w
  let new := snocBundleFlagNewIso W' d hmono hrank hc S'.f w
  have hold (i : Fin (r + 1)) : U.incl i.castSucc = (old i).hom ≫ W'.incl i :=
    snocBundleFlag_incl_castSucc W' d hmono hrank hc S'.f w i
  have hnew : U.incl (Fin.last (r + 1)) = new.hom ≫ d :=
    snocBundleFlag_incl_last W' d hmono hrank hc S'.f w
  refine ⟨U, ⟨rfl, fun i => ⟨old i, ?_⟩⟩, ⟨new, hnew.symm⟩, ?_⟩
  · rw [show (truncateBundleFlag U).incl i = U.incl i.castSucc from rfl, hold]
    simp [W', pullbackBundleFlag, e, pullbackObjFactorIso,
      Stacks.Algebraization.pullbackFactorIso, Scheme.Modules.pullbackCongr]; rfl
  · let k := (old (Fin.last r)).hom ≫ S'.f ≫ new.inv
    refine ⟨k, ?_, ⟨?_⟩⟩
    · rw [hnew, hold]
      change ((old (Fin.last r)).hom ≫ S'.f ≫ new.inv) ≫ new.hom ≫ d = _
      have hw : (S'.f ≫ new.inv) ≫ new.hom ≫ d = W'.incl (Fin.last r) := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, w]
      exact (Category.assoc _ _ _).trans (congrArg (fun x => (old (Fin.last r)).hom ≫ x) hw)
    · have hk : k = ((old (Fin.last r)).hom ≫ S'.f) ≫ new.inv := (Category.assoc _ _ _).symm
      rw [hk]
      exact cokernelCompIsIso _ _ ≪≫ cokernelEpiComp _ _ ≪≫ cokernelIsoOfShortExact hS'

variable {T : Scheme.{u}} {f : T ⟶ S} {g : T ⟶ Y} (hg : g ≫ v = f)
  {U : BundleFlag ((pb (p ≫ v)).obj V) (r + 1)}
  {U' : BundleFlag ((pb f).obj V) (r + 1)}

omit [Mono a] [Mono b] in
/-- Comparing the last inclusion over the whole tower or over the previous stage gives the
same morphism into the test ambient. -/
theorem map_stepLastIncl (k : T ⟶ P) (hk : k ≫ p = g) (hf : k ≫ (p ≫ v) = f) :
    (pb k).map (stepLastIncl W p a b j) ≫ (pullbackObjFactorIso V k hf).hom =
      inverseImageLineAlong p (cokernel.π a) j g k hk ≫ (pb g).map b ≫
        (pullbackObjFactorIso V g hg).hom := by
  have hcoh := pullbackObjFactorIso_naturality V v k hk hg rfl hf
  have hcoh' : (pullbackObjFactorIso V p (rfl : p ≫ v = p ≫ v)).hom =
      (Scheme.Modules.pullbackComp p v).hom.app V := by
    simp [pullbackObjFactorIso, Stacks.Algebraization.pullbackFactorIso,
      Scheme.Modules.pullbackCongr]
  rw [hcoh'] at hcoh
  change (pb k).map (_ ≫ (pb p).map b ≫ (Scheme.Modules.pullbackComp p v).hom.app V) ≫ _ = _
  simp only [Functor.map_comp, Category.assoc]
  have hb' : (pb k).map ((pb p).map b) ≫ (pullbackObjFactorIso ((pb v).obj V) k hk).hom =
      (pullbackObjFactorIso B k hk).hom ≫ (pb g).map b :=
    (Stacks.Algebraization.pullbackFactorIso p k g hk).hom.naturality b
  rw [hcoh, reassoc_of% hb']

omit [Mono a] [Mono b] in
/-- An old-prefix comparison of the base lift and a compatible identification of the last
member give the comparison of the full flags. Conversely the new comparison yields the
identification of the last members inside the pulled back bound. -/
theorem isBundleFlagLift_step_iff (hU : IsStepFlag W p a b j U)
    (hW : IsBundleFlagLift W (truncateBundleFlag U') g)
    (d : U'.obj (Fin.last (r + 1)) ⟶ (pb g).obj B)
    (hd : d ≫ (pb g).map b ≫ (pullbackObjFactorIso V g hg).hom = U'.incl (Fin.last (r + 1)))
    (k : T ⟶ P) (hk : k ≫ p = g) (hm : Mono ((pb g).map b)) :
    IsBundleFlagLift U U' k ↔
      ∃ e : U'.obj (Fin.last (r + 1)) ≅ (pb k).obj (pullback j ((pb p).map (cokernel.π a))),
        e.hom ≫ inverseImageLineAlong p (cokernel.π a) j g k hk = d := by
  have hf : k ≫ (p ≫ v) = f := by rw [← Category.assoc, hk, hg]
  obtain ⟨eU, heU⟩ := hU.last_iso
  have last (e : U'.obj (Fin.last (r + 1)) ≅ (pb k).obj (U.obj (Fin.last (r + 1)))) :
      e.hom ≫ (pb k).map (U.incl (Fin.last (r + 1))) ≫ (pullbackObjFactorIso V k hf).hom =
        (e ≪≫ (pb k).mapIso eU).hom ≫ inverseImageLineAlong p (cokernel.π a) j g k hk ≫
          (pb g).map b ≫ (pullbackObjFactorIso V g hg).hom := by
    rw [← heU, Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Category.assoc,
      map_stepLastIncl W p a b j hg k hk hf]
  constructor
  · rintro ⟨_, hlift⟩
    obtain ⟨e, he⟩ := hlift (Fin.last (r + 1))
    refine ⟨e ≪≫ (pb k).mapIso eU, ?_⟩
    have hcancel : Mono ((pb g).map b ≫ (pullbackObjFactorIso V g hg).hom) := mono_comp _ _
    apply (cancel_mono ((pb g).map b ≫ (pullbackObjFactorIso V g hg).hom)).mp
    exact (Category.assoc _ _ _).trans ((last e).symm.trans (he.trans hd.symm))
  · rintro ⟨e, he⟩
    have hprev : IsBundleFlagLift (truncateBundleFlag U) (truncateBundleFlag U') k := by
      apply IsBundleFlagLift.cancel_right (k := p) (hk := hU.prefix_lift)
      rwa [hk]
    refine ⟨hf, fun i => Fin.lastCases ?_ (fun i => hprev.2 i) i⟩
    let α := e ≪≫ ((pb k).mapIso eU).symm
    have hα : α ≪≫ (pb k).mapIso eU = e := by simp [α]
    refine ⟨α, ?_⟩
    rw [last, hα]
    calc
      _ = (e.hom ≫ inverseImageLineAlong p (cokernel.π a) j g k hk) ≫
          (pb g).map b ≫ (pullbackObjFactorIso V g hg).hom := (Category.assoc _ _ _).symm
      _ = _ := by rw [he, hd]

/-- To represent the next choice, it suffices that the previous stage represents the prefix
and the incidence condition factors the last test inclusion into the pulled-back bound. -/
theorem existsUnique_stepFlag_lift (hU : IsStepFlag W p a b j U)
    (hp : IsProjectiveBundleOfLines p (cokernel a) j) (hab : a ≫ b = W.incl (Fin.last r))
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b))
    (hprev : ∃! g : T ⟶ Y, IsBundleFlagLift W (truncateBundleFlag U') g)
    (hbound : ∀ (g : T ⟶ Y) (h : g ≫ v = f), IsBundleFlagLift W (truncateBundleFlag U') g →
      ∃ d : U'.obj (Fin.last (r + 1)) ⟶ (pb g).obj B,
        d ≫ (pb g).map b ≫ (pullbackObjFactorIso V g h).hom = U'.incl (Fin.last (r + 1))) :
    ∃! k : T ⟶ P, IsBundleFlagLift U U' k := by
  obtain ⟨g₀, hg₀, huniq₀⟩ := hprev
  obtain ⟨d, hd⟩ := hbound g₀ hg₀.1 hg₀
  let F := pb g₀
  let e := pullbackObjFactorIso V g₀ hg₀.1
  have hbc := mono_and_vectorBundle_pullback g₀ b inferInstance hb
  have hmb : Mono (F.map b) := hbc.1
  have : Mono (F.map b ≫ e.hom) := mono_comp _ _
  let n := Fin.last (r + 1)
  let l := (Fin.last r).castSucc
  have hl : l ≤ n := Fin.le_last _
  have : Mono (U'.incl n) := U'.mono n
  have hd' : d ≫ F.map b ≫ e.hom = U'.incl n := hd
  have : Mono d := mono_of_mono_fac hd'
  obtain ⟨a₁, ha₁⟩ := U'.nested l n hl
  have : Mono (U'.incl l) := U'.mono l
  have hm₁ : Mono a₁ := mono_of_mono_fac ha₁
  obtain ⟨e₀, he₀⟩ := hg₀.2 (Fin.last r)
  let a₁' : (truncateBundleFlag U').obj (Fin.last r) ⟶ U'.obj n := a₁
  have : Mono a₁' := hm₁
  let a₂ := e₀.inv ≫ a₁'
  have : Mono e₀.inv := inferInstance
  have : Mono a₂ := mono_comp _ _
  have hq : a₂ ≫ d = F.map a := by
    apply (cancel_mono (F.map b ≫ e.hom)).mp
    change (e₀.inv ≫ a₁) ≫ d ≫ F.map b ≫ e.hom = F.map a ≫ F.map b ≫ e.hom
    calc
      _ = (e₀.inv ≫ a₁) ≫ U'.incl n := congrArg ((e₀.inv ≫ a₁) ≫ ·) hd'
      _ = e₀.inv ≫ U'.incl l := (Category.assoc _ _ _).trans (congrArg (e₀.inv ≫ ·) ha₁)
      _ = F.map (W.incl (Fin.last r)) ≫ e.hom := by
        change e₀.inv ≫ (truncateBundleFlag U').incl (Fin.last r) = _
        rw [← he₀, Iso.inv_hom_id_assoc]
      _ = _ := by rw [← Functor.map_comp_assoc, hab]
  have hB : IsVectorBundle (cokernel (F.map b ≫ e.hom)) :=
    (Bridge.isVectorBundle_iff _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
      (cokernelCompIsIso e.hom (F.map b)).symm (h := (Bridge.isVectorBundle_iff _).mp hbc.2))
  have hD : IsVectorBundle (cokernel d) :=
    isVectorBundle_cokernel_of_comp d (F.map b ≫ e.hom) (hd'.symm ▸ U'.quotientBundle n) hB
  have hA₁ : IsVectorBundle (cokernel a₁) := isVectorBundle_cokernel_of_comp a₁ (U'.incl n)
    (ha₁.symm ▸ U'.quotientBundle l) (U'.quotientBundle n)
  have hA₂ : IsVectorBundle (cokernel a₂) :=
    (Bridge.isVectorBundle_iff _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
      (cokernelEpiComp a₁' e₀.inv).symm (h := (Bridge.isVectorBundle_iff _).mp hA₁))
  have hL := isLineSubbundle_quotientLine a₂ d
    (Bridge.hasRank_pullback g₀ (W.rank (Fin.last r))) (U'.rank n) hA₂ hD
  let S₀ := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hS₀ : S₀.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  have : Bridge.FinLocFree S₀.X₃ := (Bridge.isVectorBundle_iff _).mp ha
  have hS := Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree g₀ S₀ hS₀
  let q := F.map (cokernel.π a)
  have aux {c : F.obj (W.obj (Fin.last r)) ⟶ F.obj B} (w : c ≫ q = 0) (hc : c = F.map a) :
      (ShortComplex.mk c q w).ShortExact := by subst c; exact hS
  have hz : (a₂ ≫ d) ≫ q = 0 := hq.symm ▸ (S₀.map F).zero
  have hS' := aux hz hq
  let iso := cokernelIsoOfShortExact hS'
  let i := quotientLine a₂ d ≫ iso.hom
  have hi : IsLineSubbundle i := Bridge.isLineSubbundle_comp_iso hL iso
  have hsq : IsPullback (cokernel.π a₂) d i q :=
    isPullback_quotientLine_of_shortExact a₂ d q hz hS'
  obtain ⟨k, ⟨hk, E, hE⟩, huniq⟩ :=
    existsUnique_lift_inverseImageLine p (cokernel.π a) j hp g₀
    (cokernel.π a₂) d i hi hsq
  refine ⟨k, (isBundleFlagLift_step_iff W p a b j hg₀.1 hU hg₀ d hd k hk hmb).mpr ⟨E, hE⟩,
    fun k' hk' => ?_⟩
  have hx : IsBundleFlagLift (truncateBundleFlag U) (truncateBundleFlag U') k' :=
    ⟨hk'.1, fun i => hk'.2 i.castSucc⟩
  have hkg : k' ≫ p = g₀ := huniq₀ _ (hx.comp hU.prefix_lift)
  exact huniq _ ⟨hkg,
    (isBundleFlagLift_step_iff W p a b j hg₀.1 hU hg₀ d hd k' hkg hmb).mp hk'⟩

omit [Mono a] [Mono b] in
/-- The successive quotients of the extended flag are the old quotient lines pulled back,
followed by the tautological line. -/
theorem IsStepFlag.lineQuotientFamily (hU : IsStepFlag W p a b j U)
    (Ls : Fin r → Y.Modules) (hLs : IsLineQuotientFamily W Ls) :
    IsLineQuotientFamily U (Fin.snoc (fun i => (pb p).obj (Ls i)) L) := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [show (Fin.snoc (fun i => (pb p).obj (Ls i)) L : Fin (r + 1) → P.Modules)
        (Fin.last r) = L from Fin.snoc_last ..]
    exact hU.last_quotient
  · obtain ⟨l, hl, ⟨el⟩⟩ := hLs i
    obtain ⟨h, hW⟩ := hU.prefix_lift
    obtain ⟨e₀, he₀⟩ := hW i.castSucc
    obtain ⟨e₁, he₁⟩ := hW i.succ
    let l' := (pb p).map l
    let k := e₀.hom ≫ l' ≫ e₁.inv
    have hk : k ≫ U.incl i.castSucc.succ = U.incl i.castSucc.castSucc := by
      change k ≫ (truncateBundleFlag U).incl i.succ = (truncateBundleFlag U).incl i.castSucc
      rw [← he₁, ← he₀]
      change (e₀.hom ≫ l' ≫ e₁.inv) ≫ e₁.hom ≫ _ = _
      calc
        _ = e₀.hom ≫ l' ≫ (pb p).map (W.incl i.succ) ≫
            (pullbackObjFactorIso V p h).hom := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = _ := by
          have hmap := congrArg ((pb p).map) hl
          rw [Functor.map_comp] at hmap
          change e₀.hom ≫ (pb p).map l ≫ (pb p).map (W.incl i.succ) ≫
            (pullbackObjFactorIso V p h).hom = _
          rw [← Category.assoc ((pb p).map l), hmap]
    refine ⟨k, hk, ⟨?_⟩⟩
    have : Mono (W.incl i.castSucc) := W.mono _
    have : Mono (W.incl i.succ) := W.mono _
    have : Mono l := mono_of_mono_fac hl
    have hC : IsVectorBundle (cokernel l) := isVectorBundle_cokernel_of_comp l (W.incl i.succ)
      (hl.symm ▸ W.quotientBundle i.castSucc) (W.quotientBundle i.succ)
    let S₀ := ShortComplex.mk l (cokernel.π l) (cokernel.condition l)
    have hS₀ : S₀.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel l)
    have : Bridge.FinLocFree S₀.X₃ := (Bridge.isVectorBundle_iff _).mp hC
    have hS := Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree p S₀ hS₀
    have heq : k ≫ e₁.hom = e₀.hom ≫ l' := by
      change (e₀.hom ≫ l' ≫ e₁.inv) ≫ e₁.hom = _
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hline : (Fin.snoc (fun i => (pb p).obj (Ls i)) L : Fin (r + 1) → P.Modules)
        i.castSucc = (pb p).obj (Ls i) :=
      Fin.snoc_castSucc ..
    exact cokernel.mapIso k l' e₀ e₁ heq ≪≫ cokernelIsoOfShortExact hS ≪≫
      (pb p).mapIso el ≪≫ (eqToIso hline).symm

end Step

end TasepSchubert.Tower
