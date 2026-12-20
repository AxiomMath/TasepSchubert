/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import TasepSchubert.Proof.Chow.Generators
public import TasepSchubert.Proof.Chow.IsoPush
import TasepSchubert.Proof.Chow.LineDivisors
import TasepSchubert.Proof.Chow.PullbackRank

/-!
# Comparing the first Chern operators of isomorphic line bundles

An isomorphism transfers the local frames and the rational section without changing the
divisor. Consequently the divisor operators on two isomorphic presentations of the projective
bundle of lines act compatibly on closed integral generators.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry

universe u

/-- Apply an isomorphism of sheaves of modules to an affine frame. -/
private noncomputable def frameEquiv {Z : Scheme.{u}} {L M : Z.Modules}
    (e : L ≅ M) (V : Z.Opens) : Γ(L, V) ≃ₗ[Γ(Z, V)] Γ(M, V) :=
  LinearEquiv.ofBijective
    { toFun := e.hom.app V
      map_add' := map_add _
      map_smul' := fun r a => e.hom.app_smul r a }
    (ConcreteCategory.bijective_of_isIso (e.hom.app V))

/-- Restricting a transported section is the same as transporting the restricted section. -/
private theorem app_restrict {Z : Scheme.{u}} {L M : Z.Modules} (e : L ≅ M)
    {U V : Z.Opens} (i : U ⟶ V) (s : Γ(L, V)) :
    M.presheaf.map i.op (e.hom.app V s) = e.hom.app U (L.presheaf.map i.op s) :=
  (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality i.op) s).symm

/-- The local equations of a rational section are unchanged when the line is replaced
by an isomorphic bundle. -/
theorem IsRationalSectionDivisor.of_iso {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    {L M : Z.Modules} (e : L ≅ M) {D : AlgebraicCycle Z ℤ} (h : IsRationalSectionDivisor L D) :
    IsRationalSectionDivisor M D := by
  obtain ⟨U, s, hU, hs, h₀, h₁⟩ := h
  refine ⟨U, e.hom.app U s, hU, ?_, h₀, fun z hz => ?_⟩
  · exact fun h => hs ((ConcreteCategory.bijective_of_isIso (e.hom.app U)).1
      (h.trans (map_zero _).symm))
  · obtain ⟨V, hV, hzV, hVA, b, a, d, ha, hd, hDz, W, hW, i, j, he⟩ := h₁ z hz
    refine ⟨V, hV, hzV, hVA, b.map (frameEquiv e V), a, d, ha, hd, hDz, W, hW, i, j, ?_⟩
    change _ = Z.presheaf.map i.op a • M.presheaf.map i.op (e.hom.app V (b 0))
    rw [app_restrict, app_restrict, ← Hom.app_smul, ← Hom.app_smul, he]

/-- Comparing divisor first Chern operators on closed generators under an isomorphism of
ambient schemes. The two divisor calculations take place on the very same integral source. -/
theorem firstChern_pushIso {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (e : X ≅ Y) {L : X.Modules} {M : Y.Modules} (b : L ≅ (pullback e.hom).obj M)
    {c : AddMonoid.End (Group X)} {d : AddMonoid.End (Group Y)}
    (hc : IsFirstChernOperator L c) (hd : IsFirstChernOperator M d) (a : Group X) :
    pushIso e (c a) = d (pushIso e a) := by
  suffices (pushIso e).comp c = d.comp (pushIso e) from DFunLike.congr_fun this a
  apply hom_ext_subvarieties
  intro Z i hZ hi
  have : ((pullback (i ≫ e.hom)).obj M).IsLocallyFree :=
    (hd.1.pullback (i ≫ e.hom)).isLocallyFree
  have : ((pullback (i ≫ e.hom)).obj M).IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsLocallyFree (R := Z.ringCatSheaf) _
  let := LocallyOfFiniteType.isLocallyNoetherian i
  let := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨D, hD, hv⟩ := hc.2 Z i
  obtain ⟨F, hF, hw⟩ := hd.2 Z (i ≫ e.hom)
  let b' := (pullback i).mapIso b ≪≫ (pullbackComp i e.hom).app M
  change pushIso e (c (subvarietyClass i)) = d (pushIso e (subvarietyClass i))
  rw [pushIso_subvarietyClass, hv, hw, pushIso_cycleClass_map]
  exact (hD.of_iso b').cycleClass_map_eq (i ≫ e.hom) hF

end TasepSchubert.Chow
