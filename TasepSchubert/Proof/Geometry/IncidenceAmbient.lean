/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Chow.ProjectiveLineBundle
public import TasepSchubert.Proof.Geometry.FlagIncidenceTower
public import TasepSchubert.Proof.Geometry.GeneratedDual
public import TasepSchubert.Proof.Geometry.IncidenceBundle
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Kernel
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import TasepSchubert.Proof.Tower.ConstructionFlags
import TasepSchubert.Proof.Tower.InitialStage
import TasepSchubert.Proof.Tower.LocalSplitting

/-!
# Global generation for incidence subbundles

We embed the incidence sum into a larger trivial bundle and restrict its global
linear forms. All inclusions have locally free quotients; no flag is split globally.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open Chow Bridge Tower
open Stacks.AlgebraicGeometry.ReflexiveModules (dualMap dualSheaf)

universe u

private theorem vectorBundle_iso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    (hM : IsVectorBundle M) : IsVectorBundle N :=
  (isVectorBundle_iff _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e
    (h := (isVectorBundle_iff _).mp hM))

private theorem vectorBundle_free (Y : Scheme.{u}) (I : Type u) [Finite I] :
    IsVectorBundle (SheafOfModules.free (R := Y.ringCatSheaf) I) := by
  refine ⟨inferInstance,
    ⟨(SheafOfModules.free.generatingSections I).localGeneratorsData, ⟨?_⟩⟩⟩
  intro i
  exact ⟨inferInstanceAs (Finite I)⟩

/-- A tensor of finite locally free sheaves is finite locally free. -/
theorem vectorBundle_tensor {Y : Scheme.{u}} {M N : Y.Modules}
    (hM : IsVectorBundle M) (hN : IsVectorBundle N) :
    IsVectorBundle (Scheme.Modules.tensorObj M N) :=
  (isVectorBundle_iff _).mpr (Stacks.Chow.isFiniteLocallyFree_tensor
    ((isVectorBundle_iff _).mp hM) ((isVectorBundle_iff _).mp hN))

/-- The map between ambient tensors induced by embeddings of the two factors. -/
def tensorInclusion {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    (a : M ⟶ M') (b : N ⟶ N') :
    Scheme.Modules.tensorObj M N ⟶ Scheme.Modules.tensorObj M' N' :=
  (tRight N).map a ≫ (tLeft M').map b

private theorem tensorLeft_exact {Y : Scheme.{u}} {M : Y.Modules} (hM : IsVectorBundle M) :
    exactFunctor Y.Modules Y.Modules (tLeft M) :=
  Stacks.SheafOfModules.exact_sheafTensorObj_of_isFlat Y.sheaf
    (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree M
      ((isVectorBundle_iff _).mp hM))

private theorem tensorRight_exact {Y : Scheme.{u}} {N : Y.Modules} (hN : IsVectorBundle N) :
    exactFunctor Y.Modules Y.Modules (tRight N) :=
  Stacks.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat Y.sheaf N
    (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree N
      ((isVectorBundle_iff _).mp hN))

/-- Tensoring two subbundle inclusions gives a monomorphism with locally free quotient. -/
theorem tensorInclusion_isSubbundle {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    (a : M ⟶ M') [Mono a] (b : N ⟶ N') [Mono b]
    (hM' : IsVectorBundle M') (hN : IsVectorBundle N)
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) :
    Mono (tensorInclusion a b) ∧ IsVectorBundle (cokernel (tensorInclusion a b)) := by
  have ha' := tensorRight_exact hN
  have hb' := tensorLeft_exact hM'
  let : PreservesFiniteLimits (tRight N) := ha'.1
  let : PreservesFiniteColimits (tRight N) := ha'.2
  let : PreservesFiniteLimits (tLeft M') := hb'.1
  let : PreservesFiniteColimits (tLeft M') := hb'.2
  let : (tRight N).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  let : (tLeft M').PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : Mono ((tRight N).map a) := Functor.map_mono _ a
  have : Mono ((tLeft M').map b) := Functor.map_mono _ b
  exact ⟨mono_comp _ _, isVectorBundle_cokernel_comp _ _
    (vectorBundle_iso (PreservesCokernel.iso (tRight N) a) (vectorBundle_tensor ha hN))
    (vectorBundle_iso (PreservesCokernel.iso (tLeft M') b) (vectorBundle_tensor hM' hb))⟩

/-- The tensor product of trivial sheaves is trivial, with the product index set. -/
def tensorFreeIso {Y : Scheme.{u}} {M N : Y.Modules} {I J : Type u}
    (eM : M ≅ SheafOfModules.free I) (eN : N ≅ SheafOfModules.free J) :
    Scheme.Modules.tensorObj M N ≅ SheafOfModules.free (I × J) :=
  (tRight N).mapIso eM ≪≫ (tLeft (SheafOfModules.free I)).mapIso eN ≪≫
    Stacks.SheafOfModules.TensorProduct.freeTensorIso Y.sheaf I J

/-- The incidence sum inclusion followed by the enlargement of the two tensor factors. -/
def incidenceSumAmbientInclusion {Y : Scheme.{u}} {M N M' N' : Y.Modules} {r m : ℕ}
    (U : BundleFlag M r) (W : BundleFlag N m) (hM : IsVectorBundle M)
    (ρ : Fin m → Fin (r + 1)) (k : Fin (m + 1)) (a : M ⟶ M') (b : N ⟶ N') :
    (incidenceSum U W hM ρ k : Y.Modules) ⟶ Scheme.Modules.tensorObj M' N' :=
  (incidenceSum U W hM ρ k).arrow ≫ tensorInclusion a b

/-- The incidence sum is a subbundle in any ambient tensor obtained by enlarging both
factors by subbundle inclusions. -/
theorem incidenceSumAmbientInclusion_isSubbundle {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    {r m : ℕ} (U : BundleFlag M r) (W : BundleFlag N m)
    (hM : IsVectorBundle M) (hN : IsVectorBundle N) (hM' : IsVectorBundle M')
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1))
    (a : M ⟶ M') [Mono a] (b : N ⟶ N') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) :
    Mono (incidenceSumAmbientInclusion U W hM ρ k a b) ∧
      IsVectorBundle (cokernel (incidenceSumAmbientInclusion U W hM ρ k a b)) := by
  obtain ⟨hm, hq⟩ := tensorInclusion_isSubbundle a b hM' hN ha hb
  exact ⟨mono_comp _ _, isVectorBundle_cokernel_comp _ _
    (incidenceSum_ambientQuotient_isVectorBundle U W hM hN ρ hρ k) hq⟩

/-- If both tensor factors embed as subbundles of finite trivial bundles, then the
linear forms on their ambient tensor generate the dual of each incidence sum. -/
theorem globallyGenerated_incidenceSum_dual {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    {r m : ℕ} (U : BundleFlag M r) (W : BundleFlag N m)
    (hM : IsVectorBundle M) (hN : IsVectorBundle N)
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1))
    (a : M ⟶ M') [Mono a] (b : N ⟶ N') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b))
    {I J : Type u} [Finite I] [Finite J]
    (eM : M' ≅ SheafOfModules.free I) (eN : N' ≅ SheafOfModules.free J) :
    IsGloballyGenerated (dualSheaf (incidenceSum U W hM ρ k : Y.Modules)) := by
  let e := tensorFreeIso eM eN
  have hM' := vectorBundle_iso eM.symm (vectorBundle_free Y I)
  obtain ⟨hm, hq⟩ := incidenceSumAmbientInclusion_isSubbundle U W hM hN hM' ρ hρ k a b ha hb
  exact globallyGenerated_dual_of_trivial_ambient (incidenceSumAmbientInclusion U W hM ρ k a b)
    (incidenceSum_isVectorBundle U W hM ρ hρ k)
    (vectorBundle_iso e.symm (vectorBundle_free Y (I × J))) hq e

/-- Restriction of bilinear forms to the incidence sum is an epimorphism of sheaves.
In particular, this does not require that the two flag bundles be globally trivial. -/
theorem epi_dualMap_incidenceSumAmbientInclusion {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    {r m : ℕ} (U : BundleFlag M r) (W : BundleFlag N m)
    (hM : IsVectorBundle M) (hN : IsVectorBundle N)
    (hM' : IsVectorBundle M') (hN' : IsVectorBundle N')
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1))
    (a : M ⟶ M') [Mono a] (b : N ⟶ N') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) :
    Epi (Stacks.AlgebraicGeometry.ReflexiveModules.dualMap
      (incidenceSumAmbientInclusion U W hM ρ k a b)) := by
  obtain ⟨hm, hq⟩ := incidenceSumAmbientInclusion_isSubbundle U W hM hN hM' ρ hρ k a b ha hb
  exact epi_dualMap_of_subbundle _ (incidenceSum_isVectorBundle U W hM ρ hρ k)
    (vectorBundle_tensor hM' hN') hq

private theorem vectorBundle_dual {Y : Scheme.{u}} {B : Y.Modules} (hB : IsVectorBundle B) :
    IsVectorBundle (dualSheaf B) := (isVectorBundle_iff _).mpr
  (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf B
    ((isVectorBundle_iff _).mp hB))

/-- Near each point, restriction of ambient bilinear forms to an incidence sum has a
right inverse. This constructs the local splitting for the matrix evaluation in M4. -/
theorem exists_local_section_incidenceRestriction {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    {r m : ℕ} (U : BundleFlag M r) (W : BundleFlag N m)
    (hM : IsVectorBundle M) (hN : IsVectorBundle N)
    (hM' : IsVectorBundle M') (hN' : IsVectorBundle N')
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1))
    (a : M ⟶ M') [Mono a] (b : N ⟶ N') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) (y : Y) :
    let q := dualMap (incidenceSumAmbientInclusion U W hM ρ k a b)
    ∃ O : Y.Opens, y ∈ O ∧
      ∃ s : (dualSheaf (incidenceSum U W hM ρ k : Y.Modules)).over O ⟶
          (dualSheaf (Scheme.Modules.tensorObj M' N')).over O,
        s ≫ (SheafOfModules.overFunctor Y.ringCatSheaf O).map q = 𝟙 _ := by
  let q := dualMap (incidenceSumAmbientInclusion U W hM ρ k a b)
  have : Epi q := epi_dualMap_incidenceSumAmbientInclusion U W hM hN hM' hN' ρ hρ k a b ha hb
  exact exists_local_section_of_epi q
    (vectorBundle_dual (incidenceSum_isVectorBundle U W hM ρ hρ k)) y

/-- The bilinear forms vanishing on the incidence sum form a finite locally free
kernel, even on an arbitrary base. -/
theorem incidenceRestriction_kernel_isVectorBundle {Y : Scheme.{u}} {M N M' N' : Y.Modules}
    {r m : ℕ} (U : BundleFlag M r) (W : BundleFlag N m)
    (hM : IsVectorBundle M) (hN : IsVectorBundle N)
    (hM' : IsVectorBundle M') (hN' : IsVectorBundle N')
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1))
    (a : M ⟶ M') [Mono a] (b : N ⟶ N') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b)) :
    IsVectorBundle (kernel (dualMap (incidenceSumAmbientInclusion U W hM ρ k a b))) := by
  let q := dualMap (incidenceSumAmbientInclusion U W hM ρ k a b)
  have : Epi q := epi_dualMap_incidenceSumAmbientInclusion U W hM hN hM' hN' ρ hρ k a b ha hb
  let S := ShortComplex.kernelSequence q
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel q)
    (inferInstanceAs (Mono (kernel.ι q))) (inferInstanceAs (Epi q))
  have hD := vectorBundle_dual (vectorBundle_tensor hM' hN')
  have hC := vectorBundle_dual (incidenceSum_isVectorBundle U W hM ρ hρ k)
  exact (isVectorBundle_iff _).mpr (Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact
    S hS ((isVectorBundle_iff _).mp hD) ((isVectorBundle_iff _).mp hC))

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- Apply a map to every coefficient of the truncated polynomial bundle. -/
def shiftBundleMap {S : Scheme.{u}} {E E' : S.Modules} (a : E ⟶ E') (m : ℕ) :
    shiftBundle E m ⟶ shiftBundle E' m := biproduct.map (fun _ : Fin (m + 1) => a)

/-- Enlarging the coefficient bundle by a subbundle inclusion also enlarges the shifted
bundle by a subbundle inclusion. The quotient is obtained coefficientwise. -/
theorem shiftBundleMap_isSubbundle {S : Scheme.{u}} {E E' : S.Modules} (a : E ⟶ E') [Mono a]
    (ha : IsVectorBundle (cokernel a)) (m : ℕ) :
    Mono (shiftBundleMap a m) ∧ IsVectorBundle (cokernel (shiftBundleMap a m)) := by
  let f := shiftBundleMap a m
  let q := shiftBundleMap (cokernel.π a) m
  have hq : Epi q := biproduct.map_epi (fun _ : Fin (m + 1) => cokernel.π a)
  have w : f ≫ q = 0 := by
    apply biproduct.hom_ext
    intro j
    simp [f, q, shiftBundleMap, Category.assoc]
  have hc : IsColimit (CokernelCofork.ofπ q w) := by
    refine CokernelCofork.IsColimit.ofπ' _ w (fun t ht => ?_)
    let jE (j : Fin (m + 1)) := biproduct.ι (fun _ : Fin (m + 1) => E) j
    let jE' (j : Fin (m + 1)) := biproduct.ι (fun _ : Fin (m + 1) => E') j
    have hw (j : Fin (m + 1)) : a ≫ (jE' j ≫ t) = 0 := by
      have hh := congrArg (jE j ≫ ·) ht
      simpa [jE, jE', f, shiftBundleMap, ← Category.assoc] using hh
    let d (j : Fin (m + 1)) := cokernel.desc a (jE' j ≫ t) (hw j)
    refine ⟨biproduct.desc d, ?_⟩
    apply biproduct.hom_ext'
    intro j
    simp [q, shiftBundleMap, d, jE']
  exact ⟨biproduct.map_mono (fun _ : Fin (m + 1) => a),
    vectorBundle_iso (colimit.isoColimitCocone ⟨_, hc⟩).symm
      (isVectorBundle_shiftBundle _ ha m)⟩

/-- A finite direct sum of copies of the trivial coordinate bundle is trivial, with one
coordinate for each coefficient and each original coordinate. -/
def shiftBundleFreeIso {S : Scheme.{u}} {E : S.Modules} {J : Type u}
    (e : E ≅ SheafOfModules.free J) (m : ℕ) :
    shiftBundle E m ≅ SheafOfModules.free (Fin (m + 1) × J) := by
  let c := SheafOfModules.freeCofan (R := S.ringCatSheaf) J
  let b := (biproduct.bicone (fun _ : Fin (m + 1) => c.pt)).toCocone
  let h := Cofan.IsColimit.prod (fun _ : Fin (m + 1) => c)
    (fun _ => SheafOfModules.isColimitFreeCofan (R := S.ringCatSheaf) J)
    b (biproduct.isColimit _)
  exact biproduct.mapIso (fun _ : Fin (m + 1) => e) ≪≫
    h.coconePointUniqueUpToIso (SheafOfModules.isColimitFreeCofan (Fin (m + 1) × J))

/-- Pullback preserves vector bundles over any morphism. -/
theorem vectorBundle_pullback {S Y : Scheme.{u}} (p : Y ⟶ S) {M : S.Modules}
    (hM : IsVectorBundle M) : IsVectorBundle ((Scheme.Modules.pullback p).obj M) := by
  have := (isVectorBundle_iff _).mp hM
  exact (isVectorBundle_iff _).mpr (finLocFree_pullback p M)

/-- The pullback of a trivial coordinate bundle has the same global frame. -/
def pullbackFreeIso {S Y : Scheme.{u}} (p : Y ⟶ S) {M : S.Modules} {I : Type u}
    (e : M ≅ SheafOfModules.free I) :
    (Scheme.Modules.pullback p).obj M ≅ SheafOfModules.free I :=
  (Scheme.Modules.pullback p).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso p.toRingCatSheafHom I

/-- Global generation for the relative incidence sum on any scheme over the base. The
larger right ambient is the truncated polynomial bundle of the larger coefficient bundle. -/
theorem globallyGenerated_relativeIncidenceSum_dual {n m : ℕ} {S Y : Scheme.{u}}
    {M E M' E' : S.Modules} (A : ExtractionData n m) (hA : A.Valid) (p : Y ⟶ S)
    (U : BundleFlag M (n - 1))
    (W : BundleFlag ((Scheme.Modules.pullback p).obj (shiftBundle E m)) m)
    (hM : IsVectorBundle M) (hE : IsVectorBundle E)
    (a : M ⟶ M') [Mono a] (b : E ⟶ E') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b))
    {I J : Type u} [Finite I] [Finite J]
    (eM : M' ≅ SheafOfModules.free I) (eE : E' ≅ SheafOfModules.free J) (k : Fin (m + 1)) :
    IsGloballyGenerated (dualSheaf (incidenceSum (U.baseChange p (Iso.refl _)) W
      (vectorBundle_pullback p hM) (incidenceRankIndex A) k : Y.Modules)) := by
  obtain ⟨hbs, hbq⟩ := shiftBundleMap_isSubbundle b hb m
  obtain ⟨haP, haQ⟩ := mono_and_vectorBundle_pullback p a inferInstance ha
  obtain ⟨hbP, hbQ⟩ := mono_and_vectorBundle_pullback p (shiftBundleMap b m) hbs hbq
  exact globallyGenerated_incidenceSum_dual (U.baseChange p (Iso.refl _)) W
    (vectorBundle_pullback p hM) (vectorBundle_pullback p (isVectorBundle_shiftBundle E hE m))
    (incidenceRankIndex A) (incidenceRankIndex_antitone A hA) k
    ((Scheme.Modules.pullback p).map a) ((Scheme.Modules.pullback p).map (shiftBundleMap b m))
    haQ hbQ (pullbackFreeIso p eM) (pullbackFreeIso p (shiftBundleFreeIso eE m))

/-- On the represented tower the incidence subbundle has globally generated dual when
the two original flag ambients are subbundles of finite trivial bundles. -/
theorem globallyGenerated_towerIncidenceSum_dual {n m : ℕ} {S : Scheme.{u}}
    {M E M' E' : S.Modules} {A : ExtractionData n m} {hA : A.Valid}
    {F : BundleFlag E (n - 1)} (D : IncidenceStage A hA F (Fin.last m))
    (U : BundleFlag M (n - 1)) (hM : IsVectorBundle M) (hE : IsVectorBundle E)
    (a : M ⟶ M') [Mono a] (b : E ⟶ E') [Mono b]
    (ha : IsVectorBundle (cokernel a)) (hb : IsVectorBundle (cokernel b))
    {I J : Type u} [Finite I] [Finite J]
    (eM : M' ≅ SheafOfModules.free I) (eE : E' ≅ SheafOfModules.free J) (k : Fin (m + 1)) :
    IsGloballyGenerated (dualSheaf (towerIncidenceSum D U
      (vectorBundle_pullback D.proj hM) k : D.space.Modules)) :=
  globallyGenerated_relativeIncidenceSum_dual A hA D.proj U D.flag hM hE a b ha hb eM eE k

/-- The global generation needed in §4.4 for the incidence sum over the two varying
complete flags. The two ambient trivializations are pulled back from the coordinate
bundle over the point, not from a splitting of either tautological flag. -/
theorem globallyGenerated_twoFlagIncidenceSum_dual {n m N : ℕ} (A : ExtractionData n m)
    (hA : A.Valid) (hN : n - 1 ≤ N) (M : FlagInputs.Model Bool N)
    {Y : Scheme} (p : Y ⟶ M.X)
    (W : BundleFlag ((Scheme.Modules.pullback p).obj
      (shiftBundle ((M.flag true).obj ⟨n - 1, Nat.lt_succ_of_le hN⟩) m)) m)
    (hT : IsVectorBundle ((Scheme.Modules.pullback p).obj
      ((M.flag false).obj ⟨n - 1, Nat.lt_succ_of_le hN⟩))) (k : Fin (m + 1)) :
    IsGloballyGenerated (dualSheaf (incidenceSum
      ((initialSubflag (M.flag false) hN).baseChange p (Iso.refl _)) W hT
      (incidenceRankIndex A) k : Y.Modules)) := by
  let j : Fin (N + 1) := ⟨n - 1, Nat.lt_succ_of_le hN⟩
  have := (M.flag false).mono j
  have := (M.flag true).mono j
  let e := pullbackFreeIso M.s (Iso.refl (FlagInputs.trivial N))
  exact globallyGenerated_relativeIncidenceSum_dual A hA p (initialSubflag (M.flag false) hN) W
    ((M.flag false).rank j).isVectorBundle ((M.flag true).rank j).isVectorBundle
    ((M.flag false).incl j) ((M.flag true).incl j)
    ((M.flag false).quotientBundle j) ((M.flag true).quotientBundle j) e e k

/-- The corresponding generation result for the diagram bundles of §4.4. Use the
column flag first and the row flag second, so the decreasing profile gives the
column cutoff in each successive row. -/
theorem globallyGenerated_flagDiagram_dual {ι : Type} {N r m : ℕ}
    (M : FlagInputs.Model ι N) (col row : ι) (hr : r ≤ N) (hm : m ≤ N)
    (ρ : Fin m → Fin (r + 1)) (hρ : Antitone ρ) (k : Fin (m + 1)) :
    let h := ((M.flag col).rank ⟨r, Nat.lt_succ_of_le hr⟩).isVectorBundle
    IsGloballyGenerated (dualSheaf (incidenceSum (initialSubflag (M.flag col) hr)
      (initialSubflag (M.flag row) hm) h ρ k : M.X.Modules)) := by
  let j : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  let l : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have := (M.flag col).mono j
  have := (M.flag row).mono l
  let e := pullbackFreeIso M.s (Iso.refl (FlagInputs.trivial N))
  exact globallyGenerated_incidenceSum_dual (initialSubflag (M.flag col) hr)
    (initialSubflag (M.flag row) hm) ((M.flag col).rank j).isVectorBundle
    ((M.flag row).rank l).isVectorBundle ρ hρ k ((M.flag col).incl j) ((M.flag row).incl l)
    ((M.flag col).quotientBundle j) ((M.flag row).quotientBundle l) e e

end TasepSchubert.Geometry
