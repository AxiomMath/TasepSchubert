/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Logic.Equiv.Fin.Rotate
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Kernel
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CokernelComp
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.ShortExact
import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRank
import TasepSchubert.Bridge.ProjectiveBaseChange
import TasepSchubert.Bridge.ProjectiveLines
import TasepSchubert.Proof.Tower.ConstructionFlags
import TasepSchubert.Proof.Tower.Indices

/-!
# The next bound in the incidence tower

The ambient truncated bundle is fixed while the partial flag grows. The next bound is
its subbundle given by the degree-zero flag step and the shift of an earlier flag step.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Scheme.Modules
open Limits hiding pullback
open TasepSchubert.Bridge (FinLocFree FinLocFreeOfRank hasRank_iff isVectorBundle_iff)

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The constant summand index for the next incidence bound. -/
def stepWidthIndex {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid) (j : Fin m) :
    Fin ((n - 1) + 1) := ⟨A.b j + 1, Nat.succ_lt_succ (hA.2 j)⟩

/-- The rank index of the earlier flag step entering the bound. -/
def stepShiftIndex {n m p : ℕ} (A : ExtractionData n m) (j : Fin m)
    (hj : A.lambda j ≤ p) : Fin (p + 1) := ⟨A.lambda j, Nat.lt_succ_of_le hj⟩

/-- The direct sum underlying the next bound, for any partial flag containing the needed step. -/
abbrev stepBound {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (j : Fin m) (hj : A.lambda j ≤ p) : T.Modules :=
  (pullback f).obj (F.obj (stepWidthIndex A hA j)) ⊞ W.obj (stepShiftIndex A j hj)

/-- Include the first summand in degree zero and the second by the forward shift. -/
def stepBoundIncl {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (j : Fin m) (hj : A.lambda j ≤ p) :
    stepBound A hA F f W j hj ⟶ (pullback f).obj (shiftBundle E m) :=
  biprod.desc
    ((pullback f).map (F.incl (stepWidthIndex A hA j) ≫
      biproduct.ι (fun _ : Fin (m + 1) => E) 0))
    (W.incl (stepShiftIndex A j hj) ≫ (pullback f).map (bundleShift E m))

/-- The incidence equations for the first `p` stages in a fixed ambient of truncation `m`. -/
def IsPartialIncidenceFlag {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (hp : p ≤ m) (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p) : Prop :=
  ∀ i : Fin p, let hi : A.lambda (i.castLE hp) ≤ p :=
    (Nat.sub_le ..).trans i.isLt.le
    ∃ g : W.obj i.succ ⟶ stepBound A hA F f W (i.castLE hp) hi,
      g ≫ stepBoundIncl A hA F f W (i.castLE hp) hi = W.incl i.succ

private theorem shift_π_succ {S : Scheme.{u}} (E : S.Modules) {m : ℕ} (l : Fin m) :
    bundleShift E m ≫ biproduct.π (fun _ : Fin (m + 1) => E) l.succ =
      biproduct.π (fun _ : Fin (m + 1) => E) l.castSucc := by
  classical
  rw [bundleShift, Preadditive.sum_comp, Finset.sum_eq_single l]
  · simp
  · intro k _ hkl
    simp [Category.assoc, show k.succ ≠ l.succ from fun h => hkl (Fin.succ_inj.mp h)]
  · simp

/-- Degree vanishing only uses incidences already imposed on the partial flag. -/
theorem partialIncidence_component_eq_zero {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (hp : p ≤ m) (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (hW : IsPartialIncidenceFlag A hA F f hp W)
    (j : Fin (p + 1)) (l : Fin (m + 1)) (hjl : j.val ≤ l.val) :
    W.incl j ≫ (pullback f).map (biproduct.π (fun _ : Fin (m + 1) => E) l) = 0 := by
  revert l
  refine Fin.strong_induction_on (fun j ih => ?_) j
  intro l hjl
  by_cases hj : j = 0
  · subst j
    exact (isZero_of_hasRank_zero (W.rank 0)).eq_of_src _ _
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
  have hl : l ≠ 0 := by rintro rfl; simp at hjl
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hl
  obtain ⟨g, hg⟩ := hW i
  have hlam : A.lambda (i.castLE hp) ≤ i.val := Nat.sub_le ..
  have hki : i.val ≤ k.val := Nat.le_of_succ_le_succ hjl
  rw [← hg, Category.assoc]
  simp only [stepBoundIncl, biprod.desc_comp, Category.assoc, ← Functor.map_comp,
    shift_π_succ, biproduct.ι_π, dite_eq_right hl.symm, comp_zero, Functor.map_zero]
  rw [ih _ (Nat.lt_succ_of_le hlam) _ (hlam.trans hki)]
  simp [biprod.desc_eq]

private def shiftRotate {S : Scheme.{u}} (E : S.Modules) (m : ℕ) :
    shiftBundle E m ≅ shiftBundle E m :=
  biproduct.reindex (finRotate (m + 1)) (fun _ => E)

private theorem shiftRotate_hom {S : Scheme.{u}} (E : S.Modules) (m : ℕ) :
    (shiftRotate E m).hom = bundleShift E m +
      biproduct.π (fun _ : Fin (m + 1) => E) (Fin.last m) ≫
        biproduct.ι (fun _ : Fin (m + 1) => E) 0 := by
  classical
  unfold shiftRotate
  rw [biproduct.reindex_hom, biproduct.desc_eq, Fin.sum_univ_castSucc]
  have h (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ := by
    apply Fin.ext
    simp
  simp only [h, finRotate_last, bundleShift, Function.comp_apply]
  rfl

private theorem shiftRotate_inv {S : Scheme.{u}} (E : S.Modules) (m : ℕ) :
    (shiftRotate E m).inv = (∑ k : Fin m,
      biproduct.π (fun _ : Fin (m + 1) => E) k.succ ≫
        biproduct.ι (fun _ : Fin (m + 1) => E) k.castSucc) +
      biproduct.π (fun _ : Fin (m + 1) => E) 0 ≫
        biproduct.ι (fun _ : Fin (m + 1) => E) (Fin.last m) := by
  classical
  unfold shiftRotate
  rw [biproduct.reindex_inv, biproduct.lift_eq, Fin.sum_univ_castSucc]
  have h (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ := by
    apply Fin.ext
    simp
  simp only [h, finRotate_last, Function.comp_apply]
  rfl

private theorem shift_comp_π_zero {S : Scheme.{u}} (E : S.Modules) (m : ℕ) :
    bundleShift E m ≫ biproduct.π (fun _ : Fin (m + 1) => E) 0 = 0 := by
  classical
  rw [bundleShift, Preadditive.sum_comp]
  simp [Category.assoc]

/-- The shift on a member of the partial flag agrees with the cyclic permutation of the
ambient summands: the degree `m` component, which would wrap around, vanishes. -/
private theorem partialIncidence_shift_rotate {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (hp : p ≤ m) (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (hW : IsPartialIncidenceFlag A hA F f hp W) (j : Fin (p + 1)) :
    W.incl j ≫ (pullback f).map (bundleShift E m) =
      W.incl j ≫ (pullback f).map (shiftRotate E m).hom := by
  have h := partialIncidence_component_eq_zero A hA F f hp W hW j (Fin.last m)
    ((show j.val ≤ p from Fin.le_last j).trans hp)
  rw [shiftRotate_hom, Functor.map_add, Preadditive.comp_add, Functor.map_comp,
    ← Category.assoc, h, zero_comp, add_zero]

/-- The backwards shift recovers a partial flag member after applying the forward shift.
This is the partial-flag form of `incidence_shift_recovery`. -/
theorem partialIncidence_shift_recovery {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (hp : p ≤ m) (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (hW : IsPartialIncidenceFlag A hA F f hp W) (j : Fin (p + 1)) :
    W.incl j ≫ (pullback f).map (bundleShift E m) ≫ (pullback f).map
      (∑ k : Fin m, biproduct.π (fun _ : Fin (m + 1) => E) k.succ ≫
        biproduct.ι (fun _ : Fin (m + 1) => E) k.castSucc) = W.incl j := by
  let back := ∑ k : Fin m, biproduct.π (fun _ : Fin (m + 1) => E) k.succ ≫
    biproduct.ι (fun _ : Fin (m + 1) => E) k.castSucc
  have hback : bundleShift E m ≫ (shiftRotate E m).inv = bundleShift E m ≫ back := by
    rw [shiftRotate_inv, Preadditive.comp_add, ← Category.assoc (bundleShift E m),
      shift_comp_π_zero, zero_comp, add_zero]
  have h := congrArg (fun b => b ≫ (pullback f).map (shiftRotate E m).inv)
    (partialIncidence_shift_rotate A hA F f hp W hW j)
  change W.incl j ≫ (pullback f).map (bundleShift E m) ≫ (pullback f).map back = _
  simp only [Category.assoc, ← Functor.map_comp, hback, Iso.hom_inv_id] at h ⊢
  simpa only [(pullback f).map_id, Category.comp_id] using h

/-- The preceding flag member factors through the next bound. This uses just the incidences
in the preceding partial flag and the monotonicity of the two summand indices. -/
theorem exists_prev_to_stepBound {n m : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid)
    (F : BundleFlag E (n - 1)) (f : T ⟶ S) (j : Fin m)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) j.val)
    (hW : IsPartialIncidenceFlag A hA F f j.isLt.le W) :
    ∃ a : W.obj (Fin.last j.val) ⟶ stepBound A hA F f W j (Nat.sub_le ..),
      a ≫ stepBoundIncl A hA F f W j (Nat.sub_le ..) = W.incl (Fin.last j.val) := by
  by_cases hj : j.val = 0
  · have hz : HasRank (W.obj (Fin.last j.val)) 0 := hj ▸ W.rank (Fin.last j.val)
    exact ⟨0, (isZero_of_hasRank_zero hz).eq_of_src _ _⟩
  let i : Fin j.val := ⟨j.val - 1, by omega⟩
  let k := i.castLE j.isLt.le
  have hkj : k ≤ j := by change i.val ≤ j.val; omega
  have hki : i.succ = Fin.last j.val := by
    apply Fin.ext
    change (j.val - 1) + 1 = j.val
    omega
  have hwi := hA.1 hkj
  obtain ⟨a, ha⟩ := F.nested (stepWidthIndex A hA k) (stepWidthIndex A hA j)
    (Nat.succ_le_succ hwi)
  obtain ⟨b, hb⟩ := W.nested (stepShiftIndex A k ((Nat.sub_le ..).trans i.isLt.le))
    (stepShiftIndex A j (Nat.sub_le ..)) (lambda_monotone A hkj)
  obtain ⟨g, hg⟩ := hW i
  have hcomp : biprod.map ((pullback f).map a) b ≫
      stepBoundIncl A hA F f W j (Nat.sub_le ..) =
      stepBoundIncl A hA F f W k ((Nat.sub_le ..).trans i.isLt.le) := by
    apply biprod.hom_ext'
    · simp [stepBoundIncl, ← Functor.map_comp_assoc, ha]
    · simp [stepBoundIncl, reassoc_of% hb]
  rw [← hki]
  exact ⟨g ≫ biprod.map ((pullback f).map a) b, by rw [Category.assoc, hcomp, hg]⟩

private theorem vectorBundle_kernel_of_epi {X : Scheme.{u}} {M N : X.Modules}
    (q : M ⟶ N) [Epi q] (hM : IsVectorBundle M) (hN : IsVectorBundle N) :
    IsVectorBundle (kernel q) := by
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel q)
  exact (isVectorBundle_iff _).mpr (Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact
    S hS ((isVectorBundle_iff _).mp hM) ((isVectorBundle_iff _).mp hN))

private def cokernelIsoKernelOfRetraction {C : Type*} [Category* C] [Abelian C] {M N : C}
    (i : N ⟶ M) (p : M ⟶ N) (h : i ≫ p = 𝟙 N) : cokernel i ≅ kernel p := by
  have : IsSplitEpi p := ⟨⟨⟨i, h⟩⟩⟩
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  let s := ShortComplex.Splitting.ofExactOfSection S (ShortComplex.exact_kernel p) i h inferInstance
  let S' := ShortComplex.mk i s.r s.s_r
  let s' : S'.Splitting := ⟨p, kernel.ι p, h, s.f_r, (add_comm _ _).trans s.id⟩
  exact (cokernelIsCokernel i).coconePointUniqueUpToIso s'.gIsCokernel

private theorem vectorBundle_cokernel_of_comp {X : Scheme.{u}} {A B M : X.Modules}
    (a : A ⟶ B) (b : B ⟶ M) [Mono a] [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) :
    IsVectorBundle (cokernel (a ≫ b)) :=
  (isVectorBundle_iff _).mpr <| Stacks.Chow.GenuineChern.isFiniteLocallyFree_of_shortExact _
    (Stacks.Chow.GenuineChern.shortExact_cokernelCompSequence a b)
    ((isVectorBundle_iff _).mp ha) ((isVectorBundle_iff _).mp hb)

/-- For nested subbundles, the smaller one remains a subbundle in the larger one. -/
theorem vectorBundle_cokernel_of_subbundle_factor {X : Scheme.{u}} {A B M : X.Modules}
    (a : A ⟶ B) (b : B ⟶ M) [Mono a] [Mono b]
    (hab : IsVectorBundle (cokernel (a ≫ b))) (hb : IsVectorBundle (cokernel b)) :
    IsVectorBundle (cokernel a) := by
  exact (isVectorBundle_iff _).mpr
    (Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact _
    (Stacks.Chow.GenuineChern.shortExact_cokernelCompSequence a b)
    ((isVectorBundle_iff _).mp hab) ((isVectorBundle_iff _).mp hb))

private def cokernelBiprodDescIso {X : Scheme.{u}} {A B M : X.Modules}
    (a : A ⟶ M) (b : B ⟶ M) :
    cokernel (biprod.desc a b) ≅ cokernel (a ≫ cokernel.π b) := by
  let d := biprod.desc a b
  let q := cokernel.π b
  let q' := cokernel.π (a ≫ q)
  have h₁ : a ≫ q ≫ q' = 0 := by simp [← Category.assoc, q']
  have h₂ : b ≫ q ≫ q' = 0 := by simp [q]
  let F := cokernel.desc d (q ≫ q') (by
    change biprod.desc a b ≫ q ≫ q' = 0
    rw [biprod.desc_comp, h₁, h₂]
    simp [biprod.desc_eq])
  have hb : b ≫ cokernel.π d = 0 := by
    rw [show b = biprod.inr ≫ d by simp [d], Category.assoc, cokernel.condition, comp_zero]
  have ha : a ≫ cokernel.π d = 0 := by
    rw [show a = biprod.inl ≫ d by simp [d], Category.assoc, cokernel.condition, comp_zero]
  let G₁ := cokernel.desc b (cokernel.π d) hb
  have ha' : (a ≫ q) ≫ G₁ = 0 := by simpa [q, G₁] using ha
  let G := cokernel.desc (a ≫ q) G₁ ha'
  refine ⟨F, G, ?_, ?_⟩
  · apply (cancel_epi (cokernel.π d)).mp
    simp [F, G, G₁, q, q', d]
  · apply (cancel_epi (q ≫ q')).mp
    simp [F, G, G₁, q, q']

/-- Two inclusions in complementary degrees give a single subbundle. The first goes through
an ambient direct summand with projection killing the second. On quotienting out the second,
the first is still a subbundle of that same summand. -/
private theorem biprod_desc_subbundle {X : Scheme.{u}} {A B P M : X.Modules}
    (a : A ⟶ P) (b : B ⟶ M) (ι : P ⟶ M) (π : M ⟶ P)
    (hι : ι ≫ π = 𝟙 P) (hbπ : b ≫ π = 0) [Mono a] [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) (hP : IsVectorBundle P) :
    let d : A ⊞ B ⟶ M := biprod.desc (a ≫ ι) b
    Mono d ∧ IsVectorBundle (cokernel d) := by
  intro d
  refine ⟨?_, ?_⟩
  · constructor
    intro Z c c' hcc'
    have hdπ : d ≫ π = biprod.fst ≫ a := by
      simp [d, biprod.desc_eq, hι, hbπ]
    have hfst : c ≫ (biprod.fst : A ⊞ B ⟶ A) = c' ≫ biprod.fst := (cancel_mono a).mp (by
      simpa only [Category.assoc, hdπ] using congrArg (fun g : Z ⟶ M => g ≫ π) hcc')
    have hsnd : c ≫ (biprod.snd : A ⊞ B ⟶ B) = c' ≫ biprod.snd := (cancel_mono b).mp (by
      simp only [d, biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, hfst] at hcc'
      exact add_left_cancel hcc')
    exact biprod.hom_ext _ _ hfst hsnd
  · let q := cokernel.π b
    let e := ι ≫ q
    let r := cokernel.desc b π hbπ
    have he : e ≫ r = 𝟙 _ := by simp [e, q, r, hι]
    have : IsSplitMono e := ⟨⟨⟨r, he⟩⟩⟩
    have : IsSplitEpi r := ⟨⟨⟨e, he⟩⟩⟩
    have hf := vectorBundle_kernel_of_epi r hb hP
    have he' : IsVectorBundle (cokernel e) := (isVectorBundle_iff _).mpr
      (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
        (cokernelIsoKernelOfRetraction e r he).symm (h := (isVectorBundle_iff _).mp hf))
    have hq := vectorBundle_cokernel_of_comp a e ha he'
    let eq : (a ≫ ι) ≫ q = a ≫ e := Category.assoc ..
    let iso := cokernelBiprodDescIso (a ≫ ι) b ≪≫ cokernelIsoOfEq eq
    exact (isVectorBundle_iff _).mpr
      (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso iso.symm
        (h := (isVectorBundle_iff _).mp hq))

/-- The shifted term remains a subbundle: its inclusion is the original flag inclusion
followed by the cyclic permutation, because its last degree component vanishes. -/
theorem shiftedPartialFlag_isSubbundle {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (hp : p ≤ m) (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (hW : IsPartialIncidenceFlag A hA F f hp W) (j : Fin (p + 1)) :
    let b := W.incl j ≫ (pullback f).map (bundleShift E m)
    Mono b ∧ IsVectorBundle (cokernel b) := by
  dsimp only
  rw [partialIncidence_shift_rotate A hA F f hp W hW j]
  have := W.mono j
  refine ⟨inferInstance, (isVectorBundle_iff _).mpr ?_⟩
  exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
    (cokernelCompIsIso ((pullback f).map (shiftRotate E m).hom) (W.incl j)).symm
    (h := (isVectorBundle_iff _).mp (W.quotientBundle j))

/-- The direct sum of the two terms of the bound includes as a subbundle of the ambient. -/
theorem stepBound_isSubbundle {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (hp : p ≤ m) (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p)
    (hW : IsPartialIncidenceFlag A hA F f hp W) (j : Fin m) (hj : A.lambda j ≤ p)
    (hE : IsVectorBundle E) :
    Mono (stepBoundIncl A hA F f W j hj) ∧
      IsVectorBundle (cokernel (stepBoundIncl A hA F f W j hj)) := by
  let V := fun _ : Fin (m + 1) => E
  let k := stepWidthIndex A hA j
  let l := stepShiftIndex A j hj
  let a := (pullback f).map (F.incl k)
  let b := W.incl l ≫ (pullback f).map (bundleShift E m)
  let i := (pullback f).map (biproduct.ι V 0)
  let π := (pullback f).map (biproduct.π V 0)
  obtain ⟨hm₀, ha⟩ :=
    mono_and_vectorBundle_pullback f (F.incl k) (F.mono k) (F.quotientBundle k)
  obtain ⟨hm₁, hb⟩ := shiftedPartialFlag_isSubbundle A hA F f hp W hW l
  have : Mono a := hm₀
  have : Mono b := hm₁
  have hi : i ≫ π = 𝟙 _ := by simp [i, π, ← Functor.map_comp]
  have hbπ : b ≫ π = 0 := by
    simp [b, π, V, Category.assoc, ← Functor.map_comp, shift_comp_π_zero]
  have : FinLocFree E := (isVectorBundle_iff E).mp hE
  have hP := (isVectorBundle_iff _).mpr (Bridge.finLocFree_pullback f E)
  simpa only [stepBoundIncl, Functor.map_comp] using biprod_desc_subbundle a b i π hi hbπ ha hb hP

/-- The rank of the bound is the sum of the rank of its degree-zero and shifted summands. -/
theorem stepBound_rank {n m p : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) p) (j : Fin m) (hj : A.lambda j ≤ p) :
    HasRank (stepBound A hA F f W j hj) (A.b j + 1 + A.lambda j) := by
  let L := (pullback f).obj (F.obj (stepWidthIndex A hA j))
  let R := W.obj (stepShiftIndex A j hj)
  have hL : FinLocFreeOfRank L (A.b j + 1) :=
    (hasRank_iff _ _).mp (Bridge.hasRank_pullback f (F.rank (stepWidthIndex A hA j)))
  have hR : FinLocFreeOfRank R (A.lambda j) :=
    (hasRank_iff _ _).mp (W.rank (stepShiftIndex A j hj))
  exact (hasRank_iff _ _).mpr (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact _
    (ShortComplex.Splitting.ofHasBinaryBiproduct L R).shortExact _ _ hL hR)

theorem hasRank_cokernel_sub {X : Scheme.{u}} {A B : X.Modules}
    (a : A ⟶ B) [Mono a] (r s : ℕ) (hA : HasRank A r) (hB : HasRank B s)
    (hQ : IsVectorBundle (cokernel a)) : HasRank (cokernel a) (s - r) := by
  let C := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hC : C.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  choose U hx t ht using fun x =>
    Stacks.ProjectiveBundleSplitting.exists_isFiniteLocallyFreeOfRank_restrict
      (cokernel a) ((isVectorBundle_iff _).mp hQ) x
  apply (hasRank_iff _ _).mpr
  apply (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩) fun x => ?_
  let G := Scheme.Modules.restrictFunctor (U x).ι
  have : FinLocFreeOfRank (C.map G).X₁ r := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp
    (((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr ((hasRank_iff _ _).mp hA)).restrict
      (U x).ι)
  have : FinLocFreeOfRank (C.map G).X₂ s := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp
    (((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr ((hasRank_iff _ _).mp hB)).restrict
      (U x).ι)
  have : FinLocFreeOfRank (C.map G).X₃ (t x) := ht x
  have hr := AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact (C.map G)
    (hC.map_of_exact G) r s (t x) (⟨x, hx x⟩ : (U x).toScheme)
  have h : t x = s - r := by omega
  exact (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr (h ▸ ht x)

/-- The quotient of the next bound by the preceding flag member has the paper's rank.
The assertion holds for every factorization, not just a chosen one. -/
theorem prev_to_stepBound_properties {n m : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S) (j : Fin m)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) j.val)
    (hW : IsPartialIncidenceFlag A hA F f j.isLt.le W) (hE : IsVectorBundle E)
    (a : W.obj (Fin.last j.val) ⟶ stepBound A hA F f W j (Nat.sub_le ..))
    (ha : a ≫ stepBoundIncl A hA F f W j (Nat.sub_le ..) = W.incl (Fin.last j.val)) :
    Mono a ∧ IsVectorBundle (cokernel a) ∧ HasRank (cokernel a) (A.b j - A.d j + 1) := by
  obtain ⟨hm, hb⟩ := stepBound_isSubbundle A hA F f j.isLt.le W hW j (Nat.sub_le ..) hE
  have := W.mono (Fin.last j.val)
  have : Mono a := mono_of_mono_fac ha
  have hQ := vectorBundle_cokernel_of_subbundle_factor a
    (stepBoundIncl A hA F f W j (Nat.sub_le ..)) (ha.symm ▸ W.quotientBundle (Fin.last j.val)) hb
  have hr := hasRank_cokernel_sub a j.val _ (W.rank (Fin.last j.val))
    (stepBound_rank A hA F f W j (Nat.sub_le ..)) hQ
  have hs : A.b j + 1 + A.lambda j - j.val = A.b j - A.d j + 1 := by
    have hd := incoming_le_index A j
    have hw := incoming_le_width A hA.1 j
    unfold ExtractionData.lambda
    omega
  rw [hs] at hr
  exact ⟨inferInstance, hQ, hr⟩

/-- A subbundle sequence is still short exact after an arbitrary pullback. The quotient
identification carries the new quotient projection to the pullback of the old projection. -/
theorem subbundle_pullback_cokernel {T T' : Scheme.{u}} (g : T' ⟶ T)
    {A B : T.Modules} (a : A ⟶ B) [Mono a] (hQ : IsVectorBundle (cokernel a)) :
    Mono ((pullback g).map a) ∧
      ∃ e : cokernel ((pullback g).map a) ≅ (pullback g).obj (cokernel a),
        cokernel.π ((pullback g).map a) ≫ e.hom = (pullback g).map (cokernel.π a) := by
  let S := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  have : FinLocFree S.X₃ := (isVectorBundle_iff _).mp hQ
  have h' := shortExact_map_pullback_of_isFiniteLocallyFree g S hS
  exact ⟨h'.mono_f, ⟨Stacks.Chow.GenuineChern.cokernelIsoOfShortExact h',
    Stacks.Chow.GenuineChern.π_cokernelIsoOfShortExact_hom h'⟩⟩

/-- After pulling back the bound it is still a subbundle of the pulled-back ambient, and
quotienting by the preceding flag step commutes with that pullback and retains its rank. -/
theorem stepBound_pullback_properties {n m : ℕ} {S T T' : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S) (j : Fin m)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) j.val)
    (hW : IsPartialIncidenceFlag A hA F f j.isLt.le W) (hE : IsVectorBundle E)
    (a : W.obj (Fin.last j.val) ⟶ stepBound A hA F f W j (Nat.sub_le ..))
    (ha : a ≫ stepBoundIncl A hA F f W j (Nat.sub_le ..) = W.incl (Fin.last j.val))
    (g : T' ⟶ T) :
    let b := (pullback g).map (stepBoundIncl A hA F f W j (Nat.sub_le ..))
    Mono b ∧ IsVectorBundle (cokernel b) ∧ Mono ((pullback g).map a) ∧
      HasRank (cokernel ((pullback g).map a)) (A.b j - A.d j + 1) ∧
      ∃ e : cokernel ((pullback g).map a) ≅ (pullback g).obj (cokernel a),
        cokernel.π ((pullback g).map a) ≫ e.hom = (pullback g).map (cokernel.π a) := by
  obtain ⟨hm, hb⟩ := stepBound_isSubbundle A hA F f j.isLt.le W hW j (Nat.sub_le ..) hE
  obtain ⟨hm', hQ, hr⟩ := prev_to_stepBound_properties A hA F f j W hW hE a ha
  obtain ⟨hmono, e, he⟩ := subbundle_pullback_cokernel g a hQ
  obtain ⟨hbmono, hbQ⟩ := mono_and_vectorBundle_pullback g _ hm hb
  exact ⟨hbmono, hbQ, hmono, hasRank_of_iso e.symm (Bridge.hasRank_pullback g hr), e, he⟩

end TasepSchubert.Tower
