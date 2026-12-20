/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import StacksFrontier.AlgebraicGeometry.FlagTower.Tower
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Kernel
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
public import TasepSchubert.Defs.FlagInputs
import TasepSchubert.Proof.Chow.ProjectiveLineBundle
public import TasepSchubert.Proof.Chow.PullbackRank
import TasepSchubert.Proof.Tower.StepBundles
public import TasepSchubert.Bridge.ProjectiveLines

/-!
# The complete flag tower over the complex point

The Stacks tower builds flags of quotients. For a complete flag these are the subbundles of
complementary ranks in the opposite order. The top member is the whole ambient bundle.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Bridge FlagInputs
open Stacks.FlagTower

/-- The coordinate bundle on the point has rank `N`. -/
theorem trivial_hasRank (N : ℕ) : HasRank (trivial N) N :=
  ⟨(SheafOfModules.free.generatingSections (Fin N)).localGeneratorsData, inferInstance,
    fun _ => ⟨Equiv.refl _⟩⟩

/-- The complete flag scheme, constructed as the Stacks projective bundle tower. -/
def completeFlagTower (N : ℕ) : Σ X : Scheme, X ⟶ Point :=
  letI := finLocFree_of_rank ((hasRank_iff _ _).mp (trivial_hasRank N))
  tower N (trivial N)

/-- The universal descending kernel flag, classified by the identity on the final stage. -/
def universalKernelFlag (N : ℕ) :
    Flag ((Scheme.Modules.pullback (completeFlagTower N).2).obj (trivial N)) N :=
  letI := finLocFree_of_rank ((hasRank_iff _ _).mp (trivial_hasRank N))
  towerEquiv N (trivial N) (completeFlagTower N).2 ⟨𝟙 _, Category.id_comp _⟩

variable {S : Scheme} {N : ℕ} {M : S.Modules}

/-- Read the descending codimension flag in increasing order of rank. -/
def kernelFlagMember (F : Flag M N) (i : Fin (N + 1)) : Subobject M :=
  if h : i.val < N then F.sub (Fin.rev ⟨i.val, h⟩) else ⊤

/-- Reversing the kernel flag makes the subbundles increasing. -/
theorem kernelFlagMember_mono (F : Flag M N) : Monotone (kernelFlagMember F) := by
  intro i j hij
  by_cases hj : j.val < N
  · have hi := lt_of_le_of_lt (show i.val ≤ j.val from hij) hj
    simp only [kernelFlagMember, dite_eq_left hi, dite_eq_left hj]
    exact F.antitone (Fin.rev_strictAnti.antitone
      (show (⟨i.val, hi⟩ : Fin N) ≤ ⟨j.val, hj⟩ from hij))
  · simp [kernelFlagMember, hj]

/-- The kernel of a rank-`N-i` quotient has rank `i`, including both end terms. -/
theorem kernelFlagMember_rank (hM : HasRank M N) (F : Flag M N) (i : Fin (N + 1)) :
    HasRank (kernelFlagMember F i : S.Modules) i.val := by
  by_cases hi : i.val < N
  · let k : Fin N := Fin.rev ⟨i.val, hi⟩
    have hQ := F.rank k
    have h := shortExact_arrow_cokernel (F.sub k)
    have hB := (hasRank_iff _ _).mp hM
    have hA := Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact _ h
      (finLocFree_of_rank hB) (finLocFree_of_rank hQ)
    have hr := Stacks.Conormal.isFiniteLocallyFreeOfRank_X₁_of_shortExact _ h N (k.val + 1)
      hA hB hQ
    have hk : N - (k.val + 1) = i.val := by simp [k, Fin.rev]; omega
    simpa only [kernelFlagMember, dite_eq_left hi, k, hk] using (hasRank_iff _ _).mpr hr
  · have he : i.val = N := by omega
    rw [kernelFlagMember, dite_eq_right hi, he]
    exact (hasRank_iff _ _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
      (asIso (⊤ : Subobject M).arrow).symm ((hasRank_iff _ _).mp hM))

/-- Subbundle version of a complete kernel flag. -/
def kernelBundleFlag (hM : HasRank M N) (F : Flag M N) : BundleFlag M N where
  obj i := (kernelFlagMember F i : S.Modules)
  incl i := (kernelFlagMember F i).arrow
  mono _ := inferInstance
  rank := kernelFlagMember_rank hM F
  quotientBundle i := by
    by_cases hi : i.val < N
    · rw [kernelFlagMember, dite_eq_left hi]
      exact (isVectorBundle_iff _).mpr (finLocFree_of_rank (F.rank _))
    · rw [kernelFlagMember, dite_eq_right hi]
      let a := (⊤ : Subobject M).arrow
      have : Epi a := IsIso.epi_of_iso (⊤ : Subobject M).arrow
      exact (Chow.hasRank_zero_of_isZero (isZero_cokernel_of_epi a)).isVectorBundle
  nested _ _ hij := ⟨Subobject.ofLE _ _ (kernelFlagMember_mono F hij), Subobject.ofLE_arrow _⟩

/-- Turn an increasing rank flag back into a Stacks kernel flag. The last term, which
is the whole bundle for a complete flag, is not a kernel of positive codimension. -/
def asKernelFlag (hM : HasRank M N) (F : BundleFlag M N) : Flag M N where
  sub i := haveI := F.mono i.rev.castSucc; Subobject.mk (F.incl i.rev.castSucc)
  antitone := by
    intro i j h
    have := F.mono i.rev.castSucc
    have := F.mono j.rev.castSucc
    obtain ⟨a, ha⟩ := F.nested j.rev.castSucc i.rev.castSucc (Fin.rev_strictAnti.antitone h)
    exact Subobject.mk_le_mk_of_comm a ha
  rank i := by
    have := F.mono i.rev.castSucc
    rw [rank_cokernel_mk_iff]
    have h := Tower.hasRank_cokernel_sub (F.incl i.rev.castSucc) _ _ (F.rank _) hM
      (F.quotientBundle _)
    have he : N - i.rev.castSucc.val = i.val + 1 := by simp [Fin.rev]; omega
    exact (hasRank_iff _ _).mp (he ▸ h)

/-- The tautological subflag on `F_N`. -/
def tautologicalCompleteFlag (N : ℕ) :
    BundleFlag ((Scheme.Modules.pullback (completeFlagTower N).2).obj (trivial N)) N :=
  kernelBundleFlag ((trivial_hasRank N).pullback _) (universalKernelFlag N)

/-- The top tautological subbundle is the entire ambient bundle. -/
theorem isIso_tautological_last (N : ℕ) :
    IsIso ((tautologicalCompleteFlag N).incl (Fin.last N)) := by
  change IsIso (kernelFlagMember _ (Fin.last N)).arrow
  have topIso (P : Subobject ((Scheme.Modules.pullback (completeFlagTower N).2).obj (trivial N)))
      (hP : P = ⊤) : IsIso P.arrow := by subst P; infer_instance
  apply topIso
  exact dite_eq_right (Nat.lt_irrefl N)

end TasepSchubert.Geometry
