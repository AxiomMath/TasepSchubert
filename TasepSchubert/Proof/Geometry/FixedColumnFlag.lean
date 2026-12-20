/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.SiteChern
public import TasepSchubert.Proof.Geometry.FlagModels
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import TasepSchubert.Proof.Tower.GeometricMoment

/-!
# The fixed coordinate flag for the one-alphabet specialization

On the varying first flag variety, the column bundle is trivial with its constant coordinate
flag. Each successive quotient is a trivial line, so its divisor operator vanishes.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Bridge Tower

variable (Y : Scheme)

/-- The rank-`r` coordinate bundle on a test scheme. -/
abbrev freeN (r : ℕ) : Y.Modules := SheafOfModules.free (Fin r)

/-- Include the first `a` coordinate lines into a bundle of `b` coordinate lines. -/
def coordMap {a b : ℕ} (h : a ≤ b) : freeN Y a ⟶ freeN Y b :=
  SheafOfModules.freeMap (Fin.castLE h)

/-- Split the standard ordered basis at the end of the prefix. -/
def coordEquiv {a b : ℕ} (h : a ≤ b) : Fin a ⊕ Fin (b - a) ≃ Fin b :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The direct sum decomposition into a prefix and its complementary coordinates. -/
def coordSplit {a b : ℕ} (h : a ≤ b) : freeN Y a ⊞ freeN Y (b - a) ≅ freeN Y b :=
  biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
    (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso (coordEquiv h).toIso

private theorem coordSplit_inl {a b : ℕ} (h : a ≤ b) :
    biprod.inl ≫ (coordSplit Y h).hom = coordMap Y h := by
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin a))
  intro i
  simp only [SheafOfModules.freeCofan_inj, coordSplit, coordEquiv, Iso.trans_hom,
    biprod_isoCoprod_hom, Functor.mapIso_hom, SheafOfModules.freeFunctor_map,
    biprod.desc_comp, biprod.inl_desc, coordMap, SheafOfModules.ιFree_freeMap]
  rw [SheafOfModules.inl_freeSumIso_hom_assoc, ← Category.assoc,
    SheafOfModules.ιFree_freeMap, SheafOfModules.ιFree_freeMap]
  rfl

/-- The prefix inclusion is monic and its cokernel is the complementary coordinate bundle. -/
theorem coordMap_spec {a b : ℕ} (h : a ≤ b) :
    Mono (coordMap Y h) ∧ Nonempty (cokernel (coordMap Y h) ≅ freeN Y (b - a)) := by
  let e := coordSplit Y h
  let A := freeN Y a
  let B := freeN Y (b - a)
  let S := ShortComplex.mk (coordMap Y h) (e.inv ≫ biprod.snd) (by
    rw [← coordSplit_inl, Category.assoc, Iso.hom_inv_id_assoc, biprod.inl_snd])
  let T := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd (by simp)
  let d : T ≅ S := ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by
    simp only [T, S, Iso.refl_hom, Category.id_comp]; exact (coordSplit_inl Y h).symm)
    (by simp [T, S]; rfl)
  have hs := ((ShortComplex.Splitting.ofHasBinaryBiproduct A B).ofIso d).shortExact
  exact ⟨hs.mono_f, ⟨Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hs⟩⟩

/-- The constant coordinate flag in a trivial bundle. -/
def fixedColumnFlag (r : ℕ) : BundleFlag (freeN Y r) r where
  obj i := freeN Y i.val
  incl i := coordMap Y (Nat.le_of_lt_succ i.isLt)
  mono i := (coordMap_spec Y _).1
  rank i := ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData, inferInstance,
    fun _ => ⟨Equiv.refl _⟩⟩
  quotientBundle i := by
    let e := (coordMap_spec Y (Nat.le_of_lt_succ i.isLt)).2.some
    have h : HasRank (freeN Y (r - i.val)) (r - i.val) :=
      ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData, inferInstance,
        fun _ => ⟨Equiv.refl _⟩⟩
    exact (hasRank_of_iso e.symm h).isVectorBundle
  nested i j hij := by
    refine ⟨coordMap Y hij, ?_⟩
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin i.val))
    intro k
    simp [coordMap, SheafOfModules.freeCofan_inj, ← Category.assoc]

/-- The fixed flag's successive quotient lines are all trivial. -/
theorem fixedColumnFlag_lines (r : ℕ) :
    IsLineQuotientFamily (fixedColumnFlag Y r) (fun _ => freeN Y 1) := by
  intro i
  refine ⟨coordMap Y (Nat.le_succ i.val), ?_, ?_⟩
  · apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin i.val))
    intro k
    simp [fixedColumnFlag, coordMap, SheafOfModules.freeCofan_inj, ← Category.assoc]
  · simpa only [show i.val.succ - i.val = 1 by omega] using (coordMap_spec Y (Nat.le_succ i.val)).2

/-- The final term of the coordinate flag is the full coordinate bundle. -/
theorem isIso_fixedColumnFlag_last (r : ℕ) : IsIso ((fixedColumnFlag Y r).incl (Fin.last r)) := by
  have h : (fixedColumnFlag Y r).incl (Fin.last r) = 𝟙 _ := by
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin r))
    intro j
    simp only [fixedColumnFlag, coordMap, SheafOfModules.freeCofan_inj,
      SheafOfModules.ιFree_freeMap]
    exact (Category.comp_id _).symm
  exact h.symm ▸ (Iso.refl _).isIso_hom

/-- All column roots in the fixed flag are zero, as operators (not just on the point). -/
theorem fixedColumnFlag_roots_zero [IsNoetherian Y] (t : Y ⟶ FlagInputs.Point)
    [LocallyOfFiniteType t] (r : ℕ) : IsLineQuotientFamily (fixedColumnFlag Y r)
        (fun _ => freeN Y 1) ∧ IsFirstChernOperator (freeN Y 1) 0 := by
  refine ⟨fixedColumnFlag_lines Y r, ?_⟩
  have h : HasRank (freeN Y 1) 1 :=
    ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData, inferInstance,
      fun _ => ⟨Equiv.refl _⟩⟩
  let := invertible_of_hasRank h
  have he : freeN Y 1 ≅ SheafOfModules.unit Y.ringCatSheaf := coproductUniqueIso _
  exact (firstChernTotal_trivial t he) ▸ isFirstChernOperator_firstChernTotal ℂ t _ h

end TasepSchubert.Geometry
