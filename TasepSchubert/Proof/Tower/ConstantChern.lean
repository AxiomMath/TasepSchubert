/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.EquivariantInputs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Constant-rank Chern operators

The constant-rank Chern family in Fulton's projective formula is a graded action on the
single open-and-closed piece given by the whole scheme. The comparison requires transporting
the Segre witnesses through the canonical bundle isomorphism for pullback by the identity.
-/

public section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Scheme.Modules

universe u

/-- Transport local generating sections through a sheaf isomorphism. -/
private noncomputable def generatorsOfIso {X : Scheme.{u}} {E F : X.Modules} (e : E ≅ F)
    (q : E.LocalGeneratorsData.{u}) : F.LocalGeneratorsData.{u} where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  generators i := (q.generators i).ofEpi
    (((SheafOfModules.overFunctor X.ringCatSheaf (q.X i)).mapIso e).hom)

private theorem generatorsOfIso_free {X : Scheme.{u}} {E F : SheafOfModules.{u} X.ringCatSheaf}
    (e : E ≅ F)
    (q : E.LocalGeneratorsData.{u}) [q.IsLocallyFreeData] :
    (generatorsOfIso e q).IsLocallyFreeData := by
  refine SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.mk (q := generatorsOfIso e q) ?_
  intro i
  let e' := (SheafOfModules.overFunctor X.ringCatSheaf (q.X i)).mapIso e
  have hπ := SheafOfModules.GeneratingSections.ofEpi_π (q.generators i) e'.hom
  let : IsIso (q.generators i).π := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso
    (q := q) i
  exact Eq.mpr (congrArg IsIso hπ) (inferInstance : IsIso ((q.generators i).π ≫ e'.hom))

private theorem rank_of_iso {X : Scheme.{u}} {E F : X.Modules} {r : ℕ} (e : E ≅ F)
    (hr : HasRank E r) : HasRank F r := by
  obtain ⟨q, hq, hi⟩ := hr
  exact ⟨generatorsOfIso e q, generatorsOfIso_free e q, hi⟩

private theorem bundle_of_rank {X : Scheme.{u}} {E : X.Modules} {r : ℕ}
    (hr : HasRank E r) : IsVectorBundle E := by
  obtain ⟨q, hq, hi⟩ := hr
  refine And.intro (SheafOfModules.IsLocallyFree.mk (M := E) ⟨q, hq⟩)
    (SheafOfModules.IsFiniteType.mk (M := E) ⟨q, ?_⟩)
  refine SheafOfModules.LocalGeneratorsData.IsFiniteType.mk (p := q) (fun i => ?_)
  exact SheafOfModules.GeneratingSections.IsFiniteType.mk (σ := q.generators i)
    (Finite.of_equiv (Fin r) (hi i).some.symm)

private theorem bundle_of_iso {X : Scheme.{u}} {E F : X.Modules} (e : E ≅ F)
    (hE : IsVectorBundle E) : IsVectorBundle F := by
  obtain ⟨⟨q, hq⟩, ⟨t, ht⟩⟩ := hE
  refine And.intro (SheafOfModules.IsLocallyFree.mk (M := F) ⟨_, generatorsOfIso_free e q⟩)
    (SheafOfModules.IsFiniteType.mk (M := F) ⟨generatorsOfIso e t, ?_⟩)
  refine SheafOfModules.LocalGeneratorsData.IsFiniteType.mk (p := generatorsOfIso e t) (fun i => ?_)
  exact SheafOfModules.GeneratingSections.IsFiniteType.mk
    (σ := (generatorsOfIso e t).generators i) (ht.isFiniteType i).finite

private theorem lineSubbundle_comp_iso {X : Scheme.{u}} {L E F : X.Modules} {i : L ⟶ E}
    (hi : IsLineSubbundle i) (e : E ≅ F) : IsLineSubbundle (i ≫ e.hom) := by
  obtain ⟨hi, hr, hQ⟩ := hi
  exact ⟨inferInstance, hr, bundle_of_iso (Limits.cokernelCompIsIso e.hom i).symm hQ⟩

/-- Changing the ambient bundle by an isomorphism leaves the represented lines unchanged. -/
private theorem projectiveLines_of_iso {P X : Scheme.{u}} {p : P ⟶ X} {E F : X.Modules}
    {L : P.Modules} {i : L ⟶ (pullback p).obj E} (hP : IsProjectiveBundleOfLines p E i)
    (e : E ≅ F) : IsProjectiveBundleOfLines p F (i ≫ (pullback p).map e.hom) := by
  refine ⟨bundle_of_iso e hP.1, lineSubbundle_comp_iso hP.2.1 ((pullback p).mapIso e), ?_⟩
  intro T f M j hj
  obtain ⟨g, ⟨h, a, ha⟩, huniq⟩ := hP.2.2 T f M (j ≫ (pullback f).map e.inv)
    (lineSubbundle_comp_iso hj ((pullback f).mapIso e.symm))
  have comp (g' : T ⟶ P) (h' : g' ≫ p = f) (a' : M ≅ (pullback g').obj L) :
      a'.hom ≫ (pullback g').map (i ≫ (pullback p).map e.hom) ≫
          (pullbackComp g' p).hom.app F ≫ (pullbackCongr h').hom.app F =
        (a'.hom ≫ (pullback g').map i ≫ (pullbackComp g' p).hom.app E ≫
          (pullbackCongr h').hom.app E) ≫ (pullback f).map e.hom := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← (pullbackCongr h').hom.naturality, ← NatTrans.naturality_assoc]
    rfl
  refine ⟨g, ⟨h, a, ?_⟩, ?_⟩
  · rw [comp, ha]
    simp [← Functor.map_comp]
  · rintro g' ⟨h', a', ha'⟩
    apply huniq g'
    refine ⟨h', a', ?_⟩
    rw [comp] at ha'
    rw [← ha']
    simp [← Functor.map_comp]

/-- Segre witnesses only depend on the isomorphism class of the bundle. -/
private theorem segre_of_iso {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    {s : X ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType s] {E F : X.Modules} {r k : ℕ}
    {S : AddMonoid.End (Chow.Group X)} (e : E ≅ F) (h : IsSegreOperator s E r k S) :
    IsSegreOperator s F r k S := by
  refine ⟨rank_of_iso e h.1, ?_⟩
  obtain ⟨_, h⟩ := h
  by_cases hr : r = 0
  · simpa [hr] using h
  · simp only [ite_eq_right hr] at h ⊢
    intro Z i hZ hi
    obtain ⟨P, hN, hP, p, hp, L, j, c, push, hproj, hc, hpush, hS⟩ := h Z i
    exact ⟨P, hN, hP, p, hp, L, _, c, push, projectiveLines_of_iso hproj ((pullback i).mapIso e),
      hc, hpush, hS⟩

/-- A constant-rank Chern family acts on the single open-and-closed piece equal to the base. -/
@[tasep_schubert "lem_geometry_constant_chern_action"]
theorem gradedChernAction_of_family {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    {s : X ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType s] {E : X.Modules} {r : ℕ}
    {C : ℕ → AddMonoid.End (Chow.Group X)} (h : IsChernFamily s E r C) :
    IsGradedChernAction s E C := by
  obtain ⟨S, hS, hCS⟩ := h
  refine ⟨bundle_of_rank (hS 0).1, 1, fun _ => X, fun _ => 𝟙 X, fun x => ?_, fun _ => ?_⟩
  · exact ⟨0, ⟨x, rfl⟩, fun _ _ => Subsingleton.elim ..⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, r, C, AddMonoidHom.id _, ?_, ?_,
      fun _ _ => rfl⟩
    · suffices h : IsChernFamily s ((pullback (𝟙 X)).obj E) r C by simpa using h
      exact ⟨S, fun k => segre_of_iso ((pullbackId X).app E).symm (hS k), hCS⟩
    · intro D
      simp [AlgebraicCycle.map_id]

end TasepSchubert.Tower
