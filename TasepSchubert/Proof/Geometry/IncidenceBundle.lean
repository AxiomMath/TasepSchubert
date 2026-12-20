/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.TowerAssembly
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleTensor
import Mathlib.CategoryTheory.Subobject.Lattice
public import TasepSchubert.Proof.Tower.FlagBaseChange
import TasepSchubert.Proof.Tower.Indices

/-! # The incidence subbundle and its filtration -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open Chow Bridge
open Stacks.SheafOfModules.Tensor (sheafTensor sheafTensorFlipNatIso)

universe u

section Abelian

variable {D : Type*} [Category D] [Abelian D]

private theorem join_pushout {V : D} (B C : Subobject V) :
    IsPushout (Subobject.ofLE (B ⊓ C) B inf_le_left)
      (Subobject.ofLE (B ⊓ C) C inf_le_right)
      (Subobject.ofLE B (B ⊔ C) le_sup_left) (Subobject.ofLE C (B ⊔ C) le_sup_right) := by
  let f := Subobject.ofLE (B ⊓ C) B inf_le_left
  let g := Subobject.ofLE (B ⊓ C) C inf_le_right
  let b := Subobject.ofLE B (B ⊔ C) le_sup_left
  let c := Subobject.ofLE C (B ⊔ C) le_sup_right
  have h : IsPullback f g b c := IsPullback.of_comp_mono (m := (B ⊔ C).arrow)
    (by simp [f, g, b, c]) (by simpa [b, c] using Subobject.inf_isPullback B C)
  let i := Subobject.supIsoImage B C
  have hi : i.hom ≫ image.ι (coprod.desc B.arrow C.arrow) = (B ⊔ C).arrow :=
    (Subobject.supIsImage B C).lift_fac _
  have he : coprod.desc b c ≫ i.hom = factorThruImage (coprod.desc B.arrow C.arrow) := by
    apply (cancel_mono (image.ι _)).mp
    rw [Category.assoc, hi, image.fac]
    ext <;> simp [b, c]
  have hi' : coprod.desc b c = factorThruImage (coprod.desc B.arrow C.arrow) ≫ i.inv := by
    rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : Epi (coprod.desc b c) := by rw [hi']; infer_instance
  have hEpi : Epi (biprod.desc b (-c)) := by
    have hw : coprod.desc biprod.inl (-biprod.inr) ≫ biprod.desc b (-c) =
        coprod.desc b c := by ext <;> simp
    exact epi_of_epi_fac hw
  let k := biprod.map (𝟙 (B : D)) (-𝟙 (C : D))
  have hk : ∀ (a : (B : D) ⟶ (B ⊔ C : Subobject V)) (d : (C : D) ⟶ (B ⊔ C : Subobject V)),
      k ≫ biprod.desc a d = biprod.desc a (-d) := by
    intro a d
    ext <;> simp [k]
  have : Epi (biprod.desc b c) := epi_of_epi_fac (hk b c)
  refine ⟨h.toCommSq, ⟨h.toCommSq.isColimitEquivIsColimitCokernelCofork.symm ?_⟩⟩
  let hh := h.isLimitKernelFork
  have hw₀ : biprod.lift f (-g) ≫ biprod.desc b c = 0 := by
    simp [biprod.lift_desc, h.w, Preadditive.neg_comp]
  change IsColimit (CokernelCofork.ofπ (biprod.desc b c) hw₀)
  apply Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ hw₀)
  exact KernelFork.IsLimit.ofι' _ hw₀ fun s hss => by
      have hs : k ≫ biprod.desc b c = biprod.desc b (-c) := hk b c
      have hkk : k ≫ k = 𝟙 _ := by ext <;> simp [k]
      have hsk : s ≫ k ≫ biprod.desc b (-c) = 0 := by
        rw [← hs, ← Category.assoc k k, hkk, Category.id_comp]
        exact hss
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hh (s ≫ k)
        (by simpa only [Category.assoc] using hsk)
      change l ≫ biprod.lift f g = s ≫ k at hl
      refine ⟨l, ?_⟩
      have hw : biprod.lift f g ≫ k = biprod.lift f (-g) := by ext <;> simp [k]
      rw [← hw, ← Category.assoc, hl, Category.assoc, hkk, Category.comp_id]

private theorem compare_joins {V : D} {A B C : Subobject V} (h : A ≤ B)
    (hi : A ⊓ C = B ⊓ C) :
    IsPushout (Subobject.ofLE A B h) (Subobject.ofLE A (A ⊔ C) le_sup_left)
      (Subobject.ofLE B (B ⊔ C) le_sup_left)
      (Subobject.ofLE (A ⊔ C) (B ⊔ C) (sup_le_sup_right h C)) := by
  have hl := join_pushout A C
  have ho (I : Subobject V) (ei : I = B ⊓ C) (hb : I ≤ B) (hc : I ≤ C) :
      IsPushout (I.ofLE B hb) (I.ofLE C hc) (B.ofLE (B ⊔ C) le_sup_left)
        (C.ofLE (B ⊔ C) le_sup_right) := by
    subst I
    exact join_pushout B C
  refine IsPushout.of_left (h₁₁ := Subobject.ofLE (A ⊓ C) A inf_le_left)
    (v₁₁ := Subobject.ofLE (A ⊓ C) C inf_le_right)
    (h₂₁ := Subobject.ofLE C (A ⊔ C) le_sup_right) ?_ ?_ hl
  · simpa only [Subobject.ofLE_comp_ofLE] using
      (ho (A ⊓ C) hi (inf_le_left.trans h) inf_le_right)
  · simp only [Subobject.ofLE_comp_ofLE]

private def join_quotient {V : D} (A C : Subobject V) :
    cokernel (Subobject.ofLE A (A ⊔ C) le_sup_left) ≅
      cokernel (Subobject.ofLE (A ⊓ C) C inf_le_right) := by
  let sq := (join_pushout A C).flip
  let e := cokernel.map (Subobject.ofLE (A ⊓ C) C inf_le_right)
    (Subobject.ofLE A (A ⊔ C) le_sup_left) _ _ sq.w.symm
  have : IsIso e := isIso_cokernel_map_of_isPushout sq
  exact (asIso e).symm

private def quotient_join_of_projection {V Q H : D} {B C D₀ : Subobject V}
    (hB : B ≤ D₀) (hC : C ≤ D₀) (q : (D₀ : D) ⟶ Q)
    (wB : Subobject.ofLE B D₀ hB ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q wB))
    (e : (C : D) ⟶ H) [Epi e] (j : H ⟶ Q)
    (wC : Subobject.ofLE C D₀ hC ≫ q = e ≫ j) :
    cokernel (Subobject.ofLE (B ⊔ C) D₀ (sup_le hB hC)) ≅ cokernel j := by
  let f := Subobject.ofLE (B ⊔ C) D₀ (sup_le hB hC)
  have w : f ≫ (q ≫ cokernel.π j) = 0 := by
    apply (join_pushout B C).hom_ext
    · rw [← Category.assoc, Subobject.ofLE_comp_ofLE, ← Category.assoc, wB, zero_comp,
        comp_zero]
    · rw [← Category.assoc, Subobject.ofLE_comp_ofLE, ← Category.assoc, wC, Category.assoc,
        cokernel.condition, comp_zero, comp_zero]
  have : Epi q := Cofork.IsColimit.epi hq
  refine colimit.isoColimitCocone ⟨CokernelCofork.ofπ _ w,
    CokernelCofork.IsColimit.ofπ' _ w fun s hs => ?_⟩
  have wsB : Subobject.ofLE B D₀ hB ≫ s = 0 := by
    rw [← Subobject.ofLE_comp_ofLE B (B ⊔ C) D₀ le_sup_left (sup_le hB hC), Category.assoc]
    exact (congrArg (_ ≫ ·) hs).trans comp_zero
  have wsC : Subobject.ofLE C D₀ hC ≫ s = 0 := by
    rw [← Subobject.ofLE_comp_ofLE C (B ⊔ C) D₀ le_sup_right (sup_le hB hC), Category.assoc]
    exact (congrArg (_ ≫ ·) hs).trans comp_zero
  obtain ⟨v, hv⟩ := CokernelCofork.IsColimit.desc' hq s wsB
  change q ≫ v = s at hv
  have hvj : j ≫ v = 0 := by
    apply (cancel_epi e).mp
    rw [← Category.assoc, ← wC, Category.assoc, hv, wsC, comp_zero]
  exact ⟨cokernel.desc j v hvj, by rw [Category.assoc, cokernel.π_desc, hv]⟩

end Abelian

/-- Tensoring on the left with `M`, as an endofunctor of `Y`-modules. -/
abbrev tLeft {Y : Scheme.{u}} (M : Y.Modules) : Y.Modules ⥤ Y.Modules :=
  (sheafTensor Y.sheaf).obj M

/-- Tensoring on the right with `M`, as an endofunctor of `Y`-modules. -/
abbrev tRight {Y : Scheme.{u}} (M : Y.Modules) : Y.Modules ⥤ Y.Modules :=
  (sheafTensor Y.sheaf).flip.obj M

local notation "L" => tLeft
local notation "R" => tRight

/-- Tensoring on the left with a module is additive. -/
local instance {Y : Scheme.{u}} (M : Y.Modules) : (L M).Additive :=
  Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u,u,u,u,u} Y.sheaf M

/-- Tensoring on the right with a module is additive. -/
local instance {Y : Scheme.{u}} (M : Y.Modules) : (R M).Additive := by
  let T : Y.Modules ⥤ Y.Modules ⥤ Y.Modules := sheafTensor Y.sheaf
  have : T.Additive := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u,u,u,u,u} Y.sheaf
  constructor
  intro X Z f g
  exact NatTrans.congr_app (T.map_add (f := f) (g := g)) M

variable {Y : Scheme.{u}}

private theorem tensorRight_exact (M : Y.Modules) {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (hQ : IsVectorBundle S.X₃) : (S.map (R M)).ShortExact := by
  have hFlat := AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree S.X₃
    ((isVectorBundle_iff _).mp hQ)
  exact Stacks.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj Y.sheaf _ hS hFlat M

private theorem tensorLeft_exact (M : Y.Modules) {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (hQ : IsVectorBundle S.X₃) : (S.map (L M)).ShortExact := by
  exact ShortComplex.shortExact_of_iso
    (S.mapNatIso ((sheafTensorFlipNatIso Y.sheaf).app M).symm) (tensorRight_exact M hS hQ)

private theorem bundle_tensor {M N : Y.Modules} (hM : IsVectorBundle M)
    (hN : IsVectorBundle N) : IsVectorBundle (Scheme.Modules.tensorObj M N) :=
  (isVectorBundle_iff _).mpr (Stacks.Chow.isFiniteLocallyFree_tensor
    ((isVectorBundle_iff _).mp hM) ((isVectorBundle_iff _).mp hN))

private theorem bundle_iso {M N : Y.Modules} (e : M ≅ N) (hM : IsVectorBundle M) :
    IsVectorBundle N := (isVectorBundle_iff _).mpr
  (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e
    (h := (isVectorBundle_iff _).mp hM))

private def quotientSequence {D : Type*} [Category D] [Abelian D] {M N : D} (f : M ⟶ N) :
    ShortComplex D := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

private theorem quotientSequence_exact {D : Type*} [Category D] [Abelian D] {M N : D}
    (f : M ⟶ N) [Mono f] : (quotientSequence f).ShortExact :=
  by
    change (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact
    exact ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel f)

private theorem tensorLeft_subbundle (M : Y.Modules) {N P : Y.Modules} (f : N ⟶ P)
    [Mono f] (hM : IsVectorBundle M) (hQ : IsVectorBundle (cokernel f)) :
    Mono ((L M).map f) ∧ IsVectorBundle (cokernel ((L M).map f)) := by
  have h := tensorLeft_exact M (quotientSequence_exact f) hQ
  exact ⟨h.mono_f, bundle_iso (Stacks.Chow.GenuineChern.cokernelIsoOfShortExact h).symm
    (bundle_tensor hM hQ)⟩

private theorem tensorRight_subbundle (M : Y.Modules) {N P : Y.Modules} (f : N ⟶ P)
    [Mono f] (hM : IsVectorBundle M) (hQ : IsVectorBundle (cokernel f)) :
    Mono ((R M).map f) ∧ IsVectorBundle (cokernel ((R M).map f)) := by
  have h := tensorRight_exact M (quotientSequence_exact f) hQ
  exact ⟨h.mono_f, bundle_iso (Stacks.Chow.GenuineChern.cokernelIsoOfShortExact h).symm
    (bundle_tensor hQ hM)⟩

section Flags

variable {X V : Y.Modules} {r m : ℕ} (F : BundleFlag X r) (W : BundleFlag V m)

private theorem flag_bundle {N : Y.Modules} {s : ℕ} (G : BundleFlag N s) (i : Fin (s + 1)) :
    IsVectorBundle (G.obj i) := by
  obtain ⟨q, hq, hi⟩ := G.rank i
  refine ⟨⟨q, hq⟩, ⟨q,
    SheafOfModules.LocalGeneratorsData.IsFiniteType.mk (fun j => ?_)⟩⟩
  exact SheafOfModules.GeneratingSections.IsFiniteType.mk
    (Finite.of_equiv (Fin i.val) (hi j).some.symm)

/-- The unique transition map between two nested flag steps. -/
def flagMap {N : Y.Modules} {s : ℕ} (G : BundleFlag N s)
    {i j : Fin (s + 1)} (h : i ≤ j) : G.obj i ⟶ G.obj j :=
  (G.nested i j h).choose

@[reassoc (attr := simp)] private theorem flagMap_incl {N : Y.Modules} {s : ℕ}
    (G : BundleFlag N s) {i j : Fin (s + 1)} (h : i ≤ j) :
    flagMap G h ≫ G.incl j = G.incl i := (G.nested i j h).choose_spec

private instance {N : Y.Modules} {s : ℕ} (G : BundleFlag N s) {i j : Fin (s + 1)}
    (h : i ≤ j) : Mono (flagMap G h) := by
  have : Mono (flagMap G h ≫ G.incl j) := by rw [flagMap_incl]; exact G.mono _
  exact mono_of_mono _ (G.incl j)

private theorem flagMap_quotient {N : Y.Modules} {s : ℕ} (G : BundleFlag N s)
    {i j : Fin (s + 1)} (h : i ≤ j) : IsVectorBundle (cokernel (flagMap G h)) := by
  let := G.mono j
  exact isVectorBundle_cokernel_of_comp (flagMap G h) (G.incl j)
    (by rw [flagMap_incl]; exact G.quotientBundle i) (G.quotientBundle j)

/-- The inclusion of `F_i ⊗ W_j` into the tensor product of the two ambient sheaves. -/
def incidenceRectangleMap (i : Fin (r + 1)) (j : Fin (m + 1)) :
    Scheme.Modules.tensorObj (F.obj i) (W.obj j) ⟶ Scheme.Modules.tensorObj X V :=
  (R (W.obj j)).map (F.incl i) ≫ (L X).map (W.incl j)

variable (hX : IsVectorBundle X)

/-- Both tensor factors embed with locally free quotient, so the rectangle embeds. -/
theorem incidenceRectangleMap_mono (hX : IsVectorBundle X) (i : Fin (r + 1)) (j : Fin (m + 1)) :
    Mono (incidenceRectangleMap F W i j) := by
  have := F.mono i
  have := W.mono j
  have := (tensorRight_subbundle (W.obj j) (F.incl i) (flag_bundle W j)
    (F.quotientBundle i)).1
  have := (tensorLeft_subbundle X (W.incl j) hX (W.quotientBundle j)).1
  unfold incidenceRectangleMap
  infer_instance

/-- The rectangle as a sheaf subobject, with no choices of frames. -/
def incidenceRectangle (i : Fin (r + 1)) (j : Fin (m + 1)) :
    Subobject (Scheme.Modules.tensorObj X V) :=
  @Subobject.mk _ _ _ _ (incidenceRectangleMap F W i j) (incidenceRectangleMap_mono F W hX i j)

/-- The sum of the first `k` incidence rectangles in the ambient tensor product. The
index function specifies the rank of the first flag in each rectangle. -/
def incidenceSum (ρ : Fin m → Fin (r + 1)) (k : Fin (m + 1)) :
    Subobject (Scheme.Modules.tensorObj X V) :=
  Fin.induction ⊥ (fun j A => A ⊔ incidenceRectangle F W hX (ρ j) j.succ) k

/-- The empty incidence sum is the zero subobject. -/
@[simp] theorem incidenceSum_zero (ρ : Fin m → Fin (r + 1)) :
    incidenceSum F W hX ρ 0 = ⊥ := Fin.induction_zero ..

/-- The sum of the first `j + 1` incidence rectangles is the join of the sum of the first `j`
with the rectangle of index `j + 1`. -/
@[simp] theorem incidenceSum_succ (ρ : Fin m → Fin (r + 1)) (j : Fin m) :
    incidenceSum F W hX ρ j.succ =
      incidenceSum F W hX ρ j.castSucc ⊔ incidenceRectangle F W hX (ρ j) j.succ :=
  Fin.induction_succ ..

/-- The previous incidence sum embeds in the current one. -/
def incidenceSumInclusion (ρ : Fin m → Fin (r + 1)) (j : Fin m) :
    (incidenceSum F W hX ρ j.castSucc : Y.Modules) ⟶
      (incidenceSum F W hX ρ j.succ : Y.Modules) :=
  Subobject.ofLE _ _ (by rw [incidenceSum_succ]; exact le_sup_left)

private theorem rectangle_le (i i' : Fin (r + 1)) (j j' : Fin (m + 1))
    (hi : i ≤ i') (hj : j ≤ j') :
    incidenceRectangle F W hX i j ≤ incidenceRectangle F W hX i' j' := by
  have := incidenceRectangleMap_mono F W hX i j
  have := incidenceRectangleMap_mono F W hX i' j'
  unfold incidenceRectangle
  apply Subobject.mk_le_mk_of_comm
    ((R (W.obj j)).map (flagMap F hi) ≫ (L (F.obj i')).map (flagMap W hj))
  have hn : (L (F.obj i')).map (flagMap W hj) ≫ (R (W.obj j')).map (F.incl i') =
      (R (W.obj j)).map (F.incl i') ≫ (L X).map (flagMap W hj) :=
    ((sheafTensor Y.sheaf).map (F.incl i')).naturality (flagMap W hj)
  unfold incidenceRectangleMap
  simp only [Category.assoc, reassoc_of% hn, ← Functor.map_comp_assoc, flagMap_incl,
    ← Functor.map_comp]

private theorem incidenceColumn_mono (hX : IsVectorBundle X) (j : Fin (m + 1)) :
    Mono ((L X).map (W.incl j)) := by
  have := W.mono j
  exact (tensorLeft_subbundle X (W.incl j) hX (W.quotientBundle j)).1

private def incidenceColumn (j : Fin (m + 1)) :
    Subobject (Scheme.Modules.tensorObj X V) :=
  haveI := W.mono j
  @Subobject.mk _ _ _ _ ((L X).map (W.incl j))
    (tensorLeft_subbundle X (W.incl j) hX (W.quotientBundle j)).1

private theorem rectangle_le_column (i : Fin (r + 1)) (j k : Fin (m + 1)) (h : j ≤ k) :
    incidenceRectangle F W hX i j ≤ incidenceColumn W hX k := by
  have := incidenceRectangleMap_mono F W hX i j
  have := incidenceColumn_mono W hX k
  unfold incidenceRectangle incidenceColumn
  apply Subobject.mk_le_mk_of_comm ((R (W.obj j)).map (F.incl i) ≫ (L X).map (flagMap W h))
  rw [Category.assoc, ← Functor.map_comp, flagMap_incl, incidenceRectangleMap]

/-- The prefix of the incidence sum lies in `X ⊗ W_k`. -/
private theorem incidenceSum_le_column (ρ : Fin m → Fin (r + 1)) (k : Fin (m + 1)) :
    incidenceSum F W hX ρ k ≤ incidenceColumn W hX k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [incidenceSum_succ]
    apply sup_le _ (rectangle_le_column F W hX _ _ _ le_rfl)
    exact ih.trans (by
      have := incidenceColumn_mono W hX j.castSucc
      have := incidenceColumn_mono W hX j.succ
      unfold incidenceColumn
      apply Subobject.mk_le_mk_of_comm ((L X).map (flagMap W (Fin.castSucc_le_succ j)))
      rw [← Functor.map_comp, flagMap_incl])

/-- Intersecting a rectangle with an earlier ambient column truncates the rectangle.
The proof uses the kernel of the sheaf quotient map, not a splitting of either flag. -/
private theorem rectangle_inf_column (i : Fin (r + 1)) (j k : Fin (m + 1)) (hj : j ≤ k) :
    incidenceRectangle F W hX i k ⊓ incidenceColumn W hX j =
      incidenceRectangle F W hX i j := by
  refine le_antisymm ?_ (le_inf (rectangle_le F W hX i i j k le_rfl hj)
    (rectangle_le_column F W hX i j j le_rfl))
  let M := F.obj i
  let a := flagMap W hj
  let q := cokernel.π a
  let u := F.incl i
  let s := (L X).map (W.incl k)
  let t := (R (W.obj k)).map u
  have := incidenceColumn_mono W hX k
  have := incidenceColumn_mono W hX j
  have : Mono (t ≫ s) := incidenceRectangleMap_mono F W hX i k
  have := incidenceRectangleMap_mono F W hX i j
  have := F.mono i
  let P := incidenceRectangle F W hX i k ⊓ incidenceColumn W hX j
  have hp₁ : P ≤ Subobject.mk (t ≫ s) := inf_le_left
  have hp₂ : P ≤ Subobject.mk ((L X).map (W.incl j)) := inf_le_right
  let x := P.ofLE _ hp₁ ≫ (Subobject.underlyingIso (t ≫ s)).hom
  let y := P.ofLE _ hp₂ ≫ (Subobject.underlyingIso ((L X).map (W.incl j))).hom
  have hx : x ≫ t ≫ s = P.arrow := by simp [x]
  have hy : y ≫ (L X).map (W.incl j) = P.arrow := by simp [y]
  have he : x ≫ t = y ≫ (L X).map a := by
    apply (cancel_mono s).mp
    simpa only [Category.assoc, s, ← Functor.map_comp, a, flagMap_incl] using hx.trans hy.symm
  have hQ := flagMap_quotient W hj
  have hL := tensorLeft_exact M (quotientSequence_exact a) hQ
  have hm := (tensorRight_subbundle (cokernel a) u hQ (F.quotientBundle i)).1
  let v := (R (cokernel a)).map u
  have hn : (L M).map q ≫ v = t ≫ (L X).map q :=
    ((sheafTensor Y.sheaf).map u).naturality q
  have hz : x ≫ (L M).map q = 0 := by
    have : Mono v := hm
    apply (cancel_mono v).mp
    rw [Category.assoc, hn, ← Category.assoc, he, Category.assoc, ← Functor.map_comp,
      cokernel.condition, Functor.map_zero, comp_zero, zero_comp]
  obtain ⟨z, hz'⟩ := KernelFork.IsLimit.lift' hL.fIsKernel x hz
  change (P : Y.Modules) ⟶ (L M).obj (W.obj j) at z
  change z ≫ (L M).map a = x at hz'
  change P ≤ Subobject.mk (incidenceRectangleMap F W i j)
  refine Subobject.le_mk_of_comm z ?_
  have hn' : (R (W.obj j)).map u ≫ (L X).map a = (L M).map a ≫ t :=
    (((sheafTensor Y.sheaf).map u).naturality a).symm
  calc
    z ≫ incidenceRectangleMap F W i j = z ≫ ((R (W.obj j)).map u ≫ (L X).map a) ≫ s := by
      simp only [incidenceRectangleMap, Category.assoc, s, ← Functor.map_comp, a, flagMap_incl, u]
    _ = P.arrow := by
      rw [hn', Category.assoc ((L M).map a) t s, reassoc_of% hz', hx]

/-- The overlap of a new rectangle with the preceding incidence sum is the rectangle
with its second factor truncated by one flag step. -/
theorem incidenceSum_inf_rectangle (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (j : Fin m) :
    incidenceSum F W hX ρ j.castSucc ⊓ incidenceRectangle F W hX (ρ j) j.succ =
      incidenceRectangle F W hX (ρ j) j.castSucc := by
  refine le_antisymm ?_ (le_inf ?_ (rectangle_le F W hX _ _ _ _ le_rfl j.castSucc_le_succ))
  · rw [← rectangle_inf_column F W hX (ρ j) j.castSucc j.succ j.castSucc_le_succ, inf_comm]
    exact inf_le_inf_left _ (incidenceSum_le_column F W hX ρ j.castSucc)
  · cases m with
    | zero => exact Fin.elim0 j
    | succ m =>
      refine Fin.cases ?_ (fun k => ?_) j
      · have h0 : IsZero (W.obj 0) := isZero_of_hasRank_zero (W.rank 0)
        have hm := incidenceRectangleMap_mono F W hX (ρ 0) 0
        change Subobject.mk (incidenceRectangleMap F W (ρ 0) 0) ≤ incidenceSum F W hX ρ 0
        rw [incidenceSum_zero, le_bot_iff, Subobject.mk_eq_bot_iff_zero]
        rw [incidenceRectangleMap, h0.eq_of_src (W.incl 0) 0, Functor.map_zero, comp_zero]
      · have hk : (k.castSucc.succ : Fin (m + 2)) = k.succ.castSucc := Fin.ext rfl
        rw [← hk, incidenceSum_succ]
        exact (rectangle_le F W hX _ _ _ _
          (hρ (by exact k.castSucc_le_succ)) le_rfl).trans le_sup_right

private def incidenceQuotientTransport {D : Type*} [Category D] [Abelian D] {V : D}
    {B C B' C' : Subobject V} (h : B ≤ C) (h' : B' ≤ C') (e : B = B') (e' : C = C') :
    cokernel (B.ofLE C h) ≅ cokernel (B'.ofLE C' h') := by
  subst B' C'
  exact Iso.refl _

/-- The new layer is the current rectangle modulo its overlap with the preceding sum. -/
theorem incidenceSumQuotient (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (j : Fin m) :
    Nonempty (cokernel (incidenceSumInclusion F W hX ρ j) ≅
      Scheme.Modules.tensorObj (F.obj (ρ j))
        (cokernel (flagMap W j.castSucc_le_succ))) := by
  let A := incidenceSum F W hX ρ j.castSucc
  let C := incidenceRectangle F W hX (ρ j) j.succ
  let P := incidenceRectangle F W hX (ρ j) j.castSucc
  let a := flagMap W j.castSucc_le_succ
  let t := (L (F.obj (ρ j))).map a
  have h : P ≤ C := rectangle_le F W hX _ _ _ _ le_rfl j.castSucc_le_succ
  have := incidenceRectangleMap_mono F W hX (ρ j) j.castSucc
  have := incidenceRectangleMap_mono F W hX (ρ j) j.succ
  let ep := Subobject.underlyingIso (incidenceRectangleMap F W (ρ j) j.castSucc)
  let ec := Subobject.underlyingIso (incidenceRectangleMap F W (ρ j) j.succ)
  have hn : t ≫ incidenceRectangleMap F W (ρ j) j.succ =
      incidenceRectangleMap F W (ρ j) j.castSucc := by
    let u := F.incl (ρ j)
    have ht : t ≫ (R (W.obj j.succ)).map u =
        (R (W.obj j.castSucc)).map u ≫ (L X).map a :=
      ((sheafTensor Y.sheaf).map u).naturality a
    simp only [incidenceRectangleMap, reassoc_of% ht, u, ← Functor.map_comp, a, flagMap_incl]
  have hc : P.ofLE C h ≫ ec.hom = ep.hom ≫ t := by
    apply (cancel_mono (incidenceRectangleMap F W (ρ j) j.succ)).mp
    simp [ep, ec, Category.assoc, hn, P, C, incidenceRectangle]
  exact ⟨incidenceQuotientTransport _ le_sup_left rfl (incidenceSum_succ F W hX ρ j) ≪≫
    join_quotient A C ≪≫ incidenceQuotientTransport _ h
      (incidenceSum_inf_rectangle F W hX ρ hρ j) rfl ≪≫
    cokernel.mapIso _ _ ep ec hc ≪≫ Stacks.Chow.GenuineChern.cokernelIsoOfShortExact
      (tensorLeft_exact _ (quotientSequence_exact a) (flagMap_quotient W j.castSucc_le_succ))⟩

/-- The successive incidence quotients are finite locally free. -/
theorem incidenceSumQuotient_isVectorBundle (ρ : Fin m → Fin (r + 1))
    (hρ : Antitone ρ) (j : Fin m) :
    IsVectorBundle (cokernel (incidenceSumInclusion F W hX ρ j)) :=
  bundle_iso (incidenceSumQuotient F W hX ρ hρ j).some.symm
    (bundle_tensor (flag_bundle F (ρ j)) (flagMap_quotient W j.castSucc_le_succ))

/-- Every term of the incidence filtration is itself finite locally free. -/
theorem incidenceSum_isVectorBundle (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ)
    (k : Fin (m + 1)) : IsVectorBundle (incidenceSum F W hX ρ k : Y.Modules) := by
  induction k using Fin.induction with
  | zero =>
    rw [incidenceSum_zero]
    exact bundle_iso ((isZero_of_hasRank_zero (W.rank 0)).isoZero ≪≫
      Subobject.botCoeIsoZero.symm) (flag_bundle W 0)
  | succ j ih =>
    let f := incidenceSumInclusion F W hX ρ j
    have : Mono f := inferInstanceAs (Mono (Subobject.ofLE _ _ _))
    exact (isVectorBundle_iff _).mpr (Stacks.Chow.GenuineChern.isFiniteLocallyFree_of_shortExact
      (quotientSequence f) (quotientSequence_exact f) ((isVectorBundle_iff _).mp ih)
      ((isVectorBundle_iff _).mp (incidenceSumQuotient_isVectorBundle F W hX ρ hρ j)))

private theorem column_cokernel (j : Fin (m + 1)) :
    IsVectorBundle (cokernel (incidenceColumn W hX j).arrow) := by
  have := incidenceColumn_mono W hX j
  have := W.mono j
  let f := (L X).map (W.incl j)
  let i := Subobject.underlyingIso f
  have hi : i.hom ≫ f = (incidenceColumn W hX j).arrow := by simp [incidenceColumn, i, f]
  exact bundle_iso ((cokernelEpiComp f i.hom).symm ≪≫ cokernelIsoOfEq hi)
    (tensorLeft_subbundle X (W.incl j) hX (W.quotientBundle j)).2

private theorem column_join_cokernel (i : Fin (r + 1)) (j k : Fin (m + 1)) (h : j ≤ k) :
    IsVectorBundle (cokernel
      ((incidenceColumn W hX j ⊔ incidenceRectangle F W hX i k).arrow)) := by
  let B := incidenceColumn W hX j
  let D := incidenceColumn W hX k
  let C := incidenceRectangle F W hX i k
  let a := flagMap W h
  let u := F.incl i
  let p := (L X).map (cokernel.π a)
  let p' := (L (F.obj i)).map (cokernel.π a)
  let v := (R (cokernel a)).map u
  have := incidenceColumn_mono W hX j
  have := incidenceColumn_mono W hX k
  have := incidenceRectangleMap_mono F W hX i k
  have := F.mono i
  let eB := Subobject.underlyingIso ((L X).map (W.incl j))
  let eD := Subobject.underlyingIso ((L X).map (W.incl k))
  let eC := Subobject.underlyingIso (incidenceRectangleMap F W i k)
  have hb : B ≤ D := by
    change Subobject.mk ((L X).map (W.incl j)) ≤ Subobject.mk ((L X).map (W.incl k))
    exact Subobject.mk_le_mk_of_comm ((L X).map a) (by rw [← Functor.map_comp, flagMap_incl])
  have hc : C ≤ D := rectangle_le_column F W hX _ _ _ le_rfl
  have hba : B.ofLE D hb ≫ eD.hom = eB.hom ≫ (L X).map a := by
    apply (cancel_mono ((L X).map (W.incl k))).mp
    simp only [Category.assoc, ← Functor.map_comp, a, flagMap_incl]
    simp [eD, eB, B, D, incidenceColumn]
  have hca : C.ofLE D hc ≫ eD.hom = eC.hom ≫ (R (W.obj k)).map u := by
    apply (cancel_mono ((L X).map (W.incl k))).mp
    simp [Category.assoc, eD, eC, C, D, incidenceColumn, incidenceRectangle,
      incidenceRectangleMap, u]
  have hQ := flagMap_quotient W h
  have hp := tensorLeft_exact X (quotientSequence_exact a) hQ
  have hp' := tensorLeft_exact (F.obj i) (quotientSequence_exact a) hQ
  let q : (D : Y.Modules) ⟶ (L X).obj (cokernel a) := eD.hom ≫ p
  have hqb : B.ofLE D hb ≫ q = 0 := by
    change B.ofLE D hb ≫ eD.hom ≫ p = 0
    rw [← Category.assoc, hba, Category.assoc]
    change eB.hom ≫ (L X).map a ≫ (L X).map (cokernel.π a) = 0
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
  let iso := cokernel.mapIso _ _ eB eD hba ≪≫
    Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hp
  have hcol : IsColimit (CokernelCofork.ofπ q hqb) :=
    cokernel.cokernelIso (B.ofLE D hb) q iso (by
      simp [iso, q, p, Category.assoc,
        Stacks.Chow.GenuineChern.π_cokernelIsoOfShortExact_hom]
      rfl)
  have : Epi p' := hp'.epi_g
  have : Epi (eC.hom ≫ p') := inferInstance
  have hv : (R (W.obj k)).map u ≫ p = p' ≫ v :=
    (((sheafTensor Y.sheaf).map u).naturality (cokernel.π a)).symm
  have hw : C.ofLE D hc ≫ q = (eC.hom ≫ p') ≫ v := by
    change C.ofLE D hc ≫ eD.hom ≫ p = (eC.hom ≫ p') ≫ v
    rw [← Category.assoc, hca, Category.assoc, hv, Category.assoc]
  have h1 := bundle_iso (quotient_join_of_projection hb hc q hqb hcol _ v hw).symm
    (tensorRight_subbundle (cokernel a) u hQ (F.quotientBundle i)).2
  simpa only [Subobject.ofLE_arrow] using
    isVectorBundle_cokernel_comp ((B ⊔ C).ofLE D (sup_le hb hc)) D.arrow h1
      (column_cokernel W hX k)

/-- The incidence sum is a subbundle: its quotient in the full ambient tensor bundle
is finite locally free. -/
theorem incidenceSum_ambientQuotient_isVectorBundle (hV : IsVectorBundle V)
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1)) :
    IsVectorBundle (cokernel (incidenceSum F W hX ρ k).arrow) := by
  induction k using Fin.induction with
  | zero =>
    rw [incidenceSum_zero]
    exact bundle_iso (cokernelZeroIsoTarget.symm ≪≫ cokernelIsoOfEq Subobject.bot_arrow.symm)
      (bundle_tensor hX hV)
  | succ j ih =>
    let A := incidenceSum F W hX ρ j.castSucc
    let C := incidenceRectangle F W hX (ρ j) j.succ
    let B := incidenceColumn W hX j.castSucc
    have hAB : A ≤ B := incidenceSum_le_column F W hX ρ j.castSucc
    have hi : A ⊓ C = B ⊓ C := by
      rw [incidenceSum_inf_rectangle F W hX ρ hρ j]
      exact (inf_comm B C ▸ rectangle_inf_column F W hX (ρ j) j.castSucc j.succ
        j.castSucc_le_succ).symm
    let sq := compare_joins hAB hi
    let f := (A ⊔ C).ofLE (B ⊔ C) (sup_le_sup_right hAB C)
    let e := cokernel.map (A.ofLE B hAB) f _ _ sq.w.symm
    have : IsIso e := isIso_cokernel_map_of_isPushout sq
    have hA : IsVectorBundle (cokernel (A.ofLE B hAB)) :=
      isVectorBundle_cokernel_of_comp (A.ofLE B hAB) B.arrow
        (by simpa only [Subobject.ofLE_arrow] using ih) (column_cokernel W hX j.castSucc)
    rw [incidenceSum_succ]
    simpa only [f, Subobject.ofLE_arrow] using
      isVectorBundle_cokernel_comp f (B ⊔ C).arrow (bundle_iso (asIso e) hA)
        (column_join_cokernel F W hX (ρ j) j.castSucc j.succ j.castSucc_le_succ)

/-- The decreasing rank index `n - 1 - d_j` for the first flag. -/
def incidenceRankIndex {n m : ℕ} (A : ExtractionData n m) (j : Fin m) : Fin ((n - 1) + 1) :=
  ⟨n - 1 - A.d j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩

/-- For valid extraction data, the rank index `incidenceRankIndex` is antitone. -/
theorem incidenceRankIndex_antitone {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid) :
    Antitone (incidenceRankIndex A) := by
  intro i j hij
  exact Nat.sub_le_sub_left (incoming_monotone A hA.1 hij) _

end Flags

/-- The incidence sum on the represented final tower: the first flag is pulled back,
while the second flag is the tower's universal flag. -/
def towerIncidenceSum {n m : ℕ} {S : Scheme.{u}} {E X : S.Modules}
    {A : ExtractionData n m} {hA : A.Valid} {F : BundleFlag E (n - 1)}
    (D : IncidenceStage A hA F (Fin.last m)) (U : BundleFlag X (n - 1))
    (hX : IsVectorBundle ((Scheme.Modules.pullback D.proj).obj X)) (k : Fin (m + 1)) :
    Subobject (Scheme.Modules.tensorObj ((Scheme.Modules.pullback D.proj).obj X)
      ((Scheme.Modules.pullback D.proj).obj (shiftBundle E m))) :=
  incidenceSum (U.baseChange D.proj (Iso.refl _)) D.flag hX (incidenceRankIndex A) k

/-- Whenever the ambient factors on the tower are vector bundles, the inclusion of each
incidence sum has finite locally free quotient. -/
theorem towerIncidenceSum_ambientQuotient_isVectorBundle {n m : ℕ} {S : Scheme.{u}}
    {E X : S.Modules} {A : ExtractionData n m} {hA : A.Valid} {F : BundleFlag E (n - 1)}
    (D : IncidenceStage A hA F (Fin.last m)) (U : BundleFlag X (n - 1))
    (hX : IsVectorBundle ((Scheme.Modules.pullback D.proj).obj X))
    (hV : IsVectorBundle ((Scheme.Modules.pullback D.proj).obj (shiftBundle E m)))
    (k : Fin (m + 1)) : IsVectorBundle (cokernel (towerIncidenceSum D U hX k).arrow) :=
  incidenceSum_ambientQuotient_isVectorBundle _ _ hX hV _ (incidenceRankIndex_antitone A hA) k

/-- The line in the successive incidence quotient is the actual tautological line
recorded by the represented tower. -/
theorem towerIncidenceSumQuotient {n m : ℕ} {S : Scheme.{u}} {E X : S.Modules}
    {A : ExtractionData n m} {hA : A.Valid} {F : BundleFlag E (n - 1)}
    (D : IncidenceStage A hA F (Fin.last m)) (U : BundleFlag X (n - 1))
    (hX : IsVectorBundle ((Scheme.Modules.pullback D.proj).obj X)) (j : Fin m) :
    Nonempty (cokernel (incidenceSumInclusion (U.baseChange D.proj (Iso.refl _)) D.flag hX
      (incidenceRankIndex A) j) ≅ Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback D.proj).obj (U.obj (incidenceRankIndex A j))) (D.line j)) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := D.quotient j
  have := D.flag.mono j.succ
  have he : flagMap D.flag j.castSucc_le_succ = a :=
    (cancel_mono (D.flag.incl j.succ)).mp ((flagMap_incl _ _).trans ha.symm)
  obtain ⟨i⟩ := incidenceSumQuotient (U.baseChange D.proj (Iso.refl _)) D.flag hX
    (incidenceRankIndex A) (incidenceRankIndex_antitone A hA) j
  exact ⟨i ≪≫ (L _).mapIso (cokernelIsoOfEq he ≪≫ e)⟩

end TasepSchubert.Tower
