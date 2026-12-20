/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.CompleteFlag
public import TasepSchubert.Proof.Chow.ProjectiveComparison
import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Classification of complete subbundle flags

The universal property is stated in terms of isomorphisms of subbundles compatible with
inclusion, not just flags on complex points.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow FlagInputs Scheme.Modules
open Stacks.FlagTower Bridge

private theorem member_rev_castSucc {S : Scheme} {M : S.Modules} {N : ℕ}
    (F : Flag M N) (i : Fin N) : kernelFlagMember F i.rev.castSucc = F.sub i := by
  unfold kernelFlagMember
  exact (dite_eq_left i.rev.isLt).trans (congrArg F.sub (Fin.rev_rev i))

private theorem compare_iff {T : Scheme} {N : ℕ} (t : T ⟶ Point)
    (G : BundleFlag ((pullback t).obj (trivial N)) N) [IsIso (G.incl (Fin.last N))]
    (g : T ⟶ (completeFlagTower N).1) (h : g ≫ (completeFlagTower N).2 = t) :
    letI := finLocFree_of_rank ((hasRank_iff _ _).mp (trivial_hasRank N))
    towerEquiv N (trivial N) t ⟨g, h⟩ = asKernelFlag ((trivial_hasRank N).pullback _) G ↔
      G.MatchesAlong (tautologicalCompleteFlag N) g h := by
  let := finLocFree_of_rank ((hasRank_iff _ _).mp (trivial_hasRank N))
  let s := (completeFlagTower N).2
  let F := universalKernelFlag N
  let e := (pullbackComp g s).app (trivial N) ≪≫ (pullbackCongr h).app (trivial N)
  have he := towerEquiv_comp N (trivial N) g s ⟨𝟙 _, Category.id_comp _⟩ t h
  change towerEquiv N (trivial N) t ⟨g, h⟩ = Flag.pullback g e.symm F at he
  rw [he]
  have part (i : Fin N) :
      (Flag.pullback g e.symm F).sub i = (asKernelFlag ((trivial_hasRank N).pullback _) G).sub i ↔
      ∃ d : G.obj i.rev.castSucc ≅ (pullback g).obj (kernelFlagMember F i.rev.castSucc : _),
        d.hom ≫ (pullback g).map (kernelFlagMember F i.rev.castSucc).arrow ≫ e.hom =
          G.incl i.rev.castSucc := by
    rw [member_rev_castSucc]
    let k := i.rev.castSucc
    have := G.mono k
    have := mono_pullback_map_arrow g (F.sub i) _ (F.rank i)
    let a := (pullback g).map (F.sub i).arrow ≫ e.hom
    have : Mono a := mono_comp _ _
    change Subobject.mk a = Subobject.mk (G.incl k) ↔ _
    constructor
    · intro h'
      exact ⟨Subobject.isoOfMkEqMk _ _ h'.symm, by simp [a, k, Subobject.isoOfMkEqMk]⟩
    · rintro ⟨d, hd⟩
      exact (Subobject.mk_eq_mk_of_comm _ _ d hd).symm
  constructor
  · intro hf j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · let k := Fin.last N
      have := isIso_tautological_last N
      let a := (pullback g).map ((tautologicalCompleteFlag N).incl k) ≫ e.hom
      have : IsIso a := IsIso.comp_isIso
      refine ⟨asIso (G.incl k) ≪≫ (asIso a).symm, ?_⟩
      change (G.incl k ≫ inv a) ≫ _ ≫ _ ≫ _ = _
      have ha : (G.incl k ≫ inv a) ≫ a = G.incl k := by simp
      exact ha
    · have h' := (part i.rev).mp (congrArg (fun A => A.sub i.rev) hf)
      have hh (l : Fin N) : (l.rev.rev : Fin N) = l := Fin.rev_rev _
      rw [hh] at h'
      exact h'
  · intro hm
    apply Stacks.FlagTower.Flag.ext
    funext i
    apply (part i).mpr
    exact hm i.rev.castSucc

/-- The Stacks tower over the point represents exactly the complete subbundle flags required
in the flag positivity input. -/
theorem represents_completeFlagTower (N : ℕ) :
    RepresentsFlags (completeFlagTower N).2 (fun _ : Unit => tautologicalCompleteFlag N) := by
  refine ⟨fun _ => isIso_tautological_last N, ?_⟩
  intro T t G hG
  have := hG ()
  let := finLocFree_of_rank ((hasRank_iff _ _).mp (trivial_hasRank N))
  let e := towerEquiv N (trivial N) t
  let f := e.symm (asKernelFlag ((trivial_hasRank N).pullback t) (G ()))
  have hf := e.apply_symm_apply (asKernelFlag ((trivial_hasRank N).pullback t) (G ()))
  refine ⟨f.val, ⟨f.property, fun () => (compare_iff t (G ()) _ _).mp hf⟩, ?_⟩
  rintro g ⟨h, hg⟩
  exact congrArg Subtype.val (e.injective (((compare_iff t (G ()) g h).mpr (hg ())).trans hf.symm))

end TasepSchubert.Geometry
