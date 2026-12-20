/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.Sheaves.Module

/-!
# Inverse images of bundles of constant rank

Pulling back the trivializing opens and the free sheaves on those opens gives local
trivializations with the same number of generators.
-/

public noncomputable section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules TopologicalSpace

universe u

/-- A constant-rank bundle is locally free. -/
theorem HasRank.isLocallyFree {X : Scheme.{u}} {L : X.Modules} {r : ℕ} (hL : HasRank L r) :
    L.IsLocallyFree := by
  obtain ⟨q, hq, _⟩ := hL
  exact q.isLocallyFree

/-- A free module over an open subsite corresponds to the same free module on the open
subscheme. -/
private def overEquivFree {X : Scheme.{u}} (U : X.Opens) (I : Type u) :
    (overEquiv U).functor.obj (SheafOfModules.free I) ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) I := by
  let E := overEquiv U
  have hp : PreservesColimitsOfShape (Discrete I) E.functor :=
    E.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact (@SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ E.functor I hp
    (U.sheafOfModulesEquivOverUnit X.ringCatSheaf).symm).symm

/-- The restriction of a pulled-back module to the inverse image of an open is the
pullback of its restriction to that open. -/
private def restrictPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (L : Y.Modules) :
    ((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (L.restrict U.ι) :=
  (restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
    (pullbackComp (f ⁻¹ᵁ U).ι f).app L ≪≫
    (pullbackCongr (morphismRestrict_ι f U).symm).app L ≪≫
    ((pullbackComp (f ∣_ U) U.ι).app L).symm ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso ((restrictFunctorIsoPullback U.ι).app L).symm

/-- Pullback preserves the specified rank of a bundle. -/
theorem HasRank.pullback {X Y : Scheme.{u}} {L : Y.Modules} {r : ℕ} (hL : HasRank L r)
    (f : X ⟶ Y) : HasRank ((Scheme.Modules.pullback f).obj L) r := by
  obtain ⟨q, hq, hr⟩ := hL
  let M := (Scheme.Modules.pullback f).obj L
  let V : q.I → X.Opens := fun j => f ⁻¹ᵁ q.X j
  have hcover : (Opens.grothendieckTopology X).CoversTop V := by
    exact (Opens.coversTop_iff X V).mpr
      (IsOpenCover.comap ((Opens.coversTop_iff Y q.X).mp q.coversTop) f.base.hom)
  let iso (j : q.I) : SheafOfModules.free (q.generators j).I ≅ M.over (V j) := by
    let U : Y.Opens := q.X j
    let I := (q.generators j).I
    have : IsIso (q.generators j).π := hq.isIso j
    letI : (SheafOfModules.pushforward (f ∣_ U).toRingCatSheafHom).IsRightAdjoint :=
      (pullbackPushforwardAdjunction (f ∣_ U)).isRightAdjoint
    have hjL : L.restrict U.ι ≅ SheafOfModules.free I :=
      ((overFunctorEquiv U).app L).symm ≪≫
        (overEquiv U).functor.mapIso (asIso (q.generators j).π).symm ≪≫ overEquivFree U I
    have hjM : M.restrict (V j).ι ≅ SheafOfModules.free I :=
      restrictPullbackIso f U L ≪≫ (Scheme.Modules.pullback (f ∣_ U)).mapIso hjL ≪≫
        SheafOfModules.pullbackObjFreeIso (f ∣_ U).toRingCatSheafHom I
    exact (overEquiv (V j)).functor.preimageIso
      (overEquivFree (V j) I ≪≫ hjM.symm ≪≫ ((overFunctorEquiv (V j)).app M).symm)
  let q' : M.LocalGeneratorsData :=
    { I := q.I
      X := V
      coversTop := hcover
      generators := fun j => (SheafOfModules.free.generatingSections _).ofEpi (iso j).hom }
  refine ⟨q', ?_, hr⟩
  constructor
  intro j
  change IsIso (((SheafOfModules.free.generatingSections _).ofEpi (iso j).hom).π)
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  exact (Iso.refl _ ≪≫ iso j).isIso_hom

end TasepSchubert.Chow
