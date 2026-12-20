/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.ConstructionFlags
public import TasepSchubert.Proof.Tower.StepBundles
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Transport of the moving bound to a test scheme

A lift of the previous flag identifies its shifted member and the constant summand after
pullback. Together these identifications give the isomorphism of the bounds, compatible
with their inclusion into the full ambient. No flatness of the test morphism is needed.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow
open CategoryTheory.Limits
open Stacks.Algebraization (pullbackObjFactorIso pullbackFactorIso)

universe u

attribute [local instance] Abelian.hasFiniteBiproducts
local notation "pb" => Scheme.Modules.pullback

variable {n m k : ℕ} {S Y T : Scheme.{u}} {E : S.Modules} (A : ExtractionData n m)
  (hA : A.Valid) (F : BundleFlag E (n - 1)) {p : Y ⟶ S} {f : T ⟶ S}
  (W : BundleFlag ((pb p).obj (shiftBundle E m)) k)
  (U : BundleFlag ((pb f).obj (shiftBundle E m)) k)
  (g : T ⟶ Y) (h : g ≫ p = f)

/-- The moving bound of a lifted flag is the pullback of the old bound, as a subobject of
the same ambient sheaf. Only the comparison isomorphism at the lambda-th step enters. -/
theorem exists_boundIso (j : Fin m) (hj : A.lambda j ≤ k)
    (e : U.obj (stepShiftIndex A j hj) ≅ (pb g).obj (W.obj (stepShiftIndex A j hj)))
    (he : e.hom ≫ (pb g).map (W.incl _) ≫ (pullbackObjFactorIso (shiftBundle E m) g h).hom =
      U.incl (stepShiftIndex A j hj)) :
    ∃ θ : stepBound A hA F f U j hj ≅ (pb g).obj (stepBound A hA F p W j hj),
      θ.hom ≫ (pb g).map (stepBoundIncl A hA F p W j hj) ≫
        (pullbackObjFactorIso (shiftBundle E m) g h).hom = stepBoundIncl A hA F f U j hj := by
  let V := shiftBundle E m
  let B := F.obj (stepWidthIndex A hA j)
  let b : B ⟶ V := F.incl _ ≫ biproduct.ι (fun _ : Fin (m + 1) => E) 0
  let z := bundleShift E m
  let K := pullbackFactorIso p g f h
  have : (pb g).IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  have : PreservesBinaryBiproducts (pb g) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let θ := biprod.mapIso (K.app B).symm e ≪≫
    ((pb g).mapBiprod ((pb p).obj B) (W.obj (stepShiftIndex A j hj))).symm
  refine ⟨θ, ?_⟩
  change ((biprod.map (K.inv.app B) e.hom) ≫ ((pb g).mapBiprod _ _).inv) ≫
    (pb g).map (biprod.desc ((pb p).map b) (W.incl _ ≫ (pb p).map z)) ≫ K.hom.app V =
    biprod.desc ((pb f).map b) (U.incl _ ≫ (pb f).map z)
  rw [Category.assoc, ← Category.assoc ((pb g).mapBiprod _ _).inv,
    biprod.mapBiprod_inv_map_desc, biprod.desc_comp, biprod.map_desc]
  congr 1
  · change K.inv.app B ≫ ((pb p) ⋙ (pb g)).map b ≫ K.hom.app V = _
    rw [← K.inv.naturality_assoc, K.inv_hom_id_app, Category.comp_id]
  · rw [Functor.map_comp, Category.assoc]
    change e.hom ≫ (pb g).map (W.incl _) ≫ ((pb p) ⋙ (pb g)).map z ≫ K.hom.app V = _
    rw [K.hom.naturality, ← Category.assoc _ (K.hom.app V), ← Category.assoc]
    change (e.hom ≫ (pb g).map (W.incl _) ≫ (pullbackObjFactorIso V g h).hom) ≫ _ = _
    rw [he]

/-- Partial incidence is preserved under pullback of a flag up to the comparison on each
subbundle. Integral or reduced test schemes are not required. -/
theorem partialIncidence_of_lift {hk : k ≤ m} (hW : IsPartialIncidenceFlag A hA F p hk W)
    (hg : IsBundleFlagLift W U g) : IsPartialIncidenceFlag A hA F f hk U := by
  obtain ⟨h, hs⟩ := hg
  intro i
  obtain ⟨a, ha⟩ := hW i
  obtain ⟨e, he⟩ := hs i.succ
  obtain ⟨l, hl⟩ := hs (stepShiftIndex A (i.castLE hk) ((Nat.sub_le ..).trans i.isLt.le))
  obtain ⟨θ, hθ⟩ := exists_boundIso A hA F W U g h _ _ l hl
  refine ⟨e.hom ≫ (pb g).map a ≫ θ.inv, ?_⟩
  rw [← hθ, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, ha]
  exact he

end TasepSchubert.Tower
