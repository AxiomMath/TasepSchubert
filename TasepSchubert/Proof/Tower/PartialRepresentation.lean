/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.InitialStage
public import TasepSchubert.Proof.Tower.StepBundles
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The relative incidence functor on prefixes

Before all the lines have been chosen, represent the same incidence equations on the
shorter flag in the unchanged ambient space. At full length the factorization through the
biproduct bound is exactly the pair of maps in `Chow.IsIncidenceFlag`.
-/

@[expose] public section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n m : ℕ} {S T Y : Scheme.{u}} {E : S.Modules} (A : ExtractionData n m) (hA : A.Valid)
    (F : BundleFlag E (n - 1))

/-- A partial incidence flag scheme represents precisely the first `k` choices over all
schemes over `S`; the truncation degree of the ambient bundle does not change. -/
def RepresentsPartialIncidence {k : ℕ} (hk : k ≤ m) (p : Y ⟶ S)
    (W : BundleFlag ((pullback p).obj (shiftBundle E m)) k) : Prop :=
  IsPartialIncidenceFlag A hA F p hk W ∧ ∀ (T : Scheme.{u}) (f : T ⟶ S)
    (U : BundleFlag ((pullback f).obj (shiftBundle E m)) k),
    IsPartialIncidenceFlag A hA F f hk U → ∃! g, IsBundleFlagLift W U g

/-- The identity over the base represents the empty prefix in the *full* ambient. -/
theorem representsPartialIncidence_zero (hF : IsIso (F.incl (Fin.last (n - 1)))) :
    RepresentsPartialIncidence A hA F (Nat.zero_le m) (𝟙 S) (initialStageFlag F hF m) :=
  ⟨fun i => Fin.elim0 i, fun _ f U _ => existsUnique_lift_initial _ f U⟩

/-- At full length the biproduct factorization is exactly the given incidence condition. -/
theorem partialIncidenceFlag_full_iff (f : T ⟶ S)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) m) :
    IsPartialIncidenceFlag A hA F f le_rfl W ↔ IsIncidenceFlag A hA F f W := by
  constructor
  · intro h j
    obtain ⟨a, ha⟩ := h j
    refine ⟨a ≫ biprod.fst, a ≫ biprod.snd, ?_⟩
    rw [← ha]
    simp only [stepBoundIncl, biprod.desc_eq, Preadditive.comp_add]
    rfl
  · intro h j
    obtain ⟨g, k, e⟩ := h j
    refine ⟨biprod.lift g k, ?_⟩
    exact biprod.lift_desc.trans e

/-- A representing full prefix is a representing incidence scheme in the sense of
`Chow.IsIncidenceFlagScheme`. -/
theorem RepresentsPartialIncidence.full {p : Y ⟶ S}
    {W : BundleFlag ((pullback p).obj (shiftBundle E m)) m}
    (h : RepresentsPartialIncidence A hA F le_rfl p W) : IsIncidenceFlagScheme A hA F p W :=
  ⟨(partialIncidenceFlag_full_iff A hA F p W).mp h.1, fun T f U hU =>
    h.2 T f U ((partialIncidenceFlag_full_iff A hA F f U).mpr hU)⟩

/-- Forgetting the last member keeps all earlier incidences. -/
theorem IsPartialIncidenceFlag.truncate {k : ℕ} {hk : k + 1 ≤ m} {f : T ⟶ S}
    {U : BundleFlag ((pullback f).obj (shiftBundle E m)) (k + 1)}
    (h : IsPartialIncidenceFlag A hA F f hk U) :
    IsPartialIncidenceFlag A hA F f (Nat.le_of_succ_le hk) (truncateBundleFlag U) :=
  fun i => h i.castSucc

/-- Appending one incidence equation to a truncated flag gives the full list of incidences. -/
theorem isPartialIncidenceFlag_succ {k : ℕ} {hk : k + 1 ≤ m} {f : T ⟶ S}
    {U : BundleFlag ((pullback f).obj (shiftBundle E m)) (k + 1)}
    (h : IsPartialIncidenceFlag A hA F f (Nat.le_of_succ_le hk) (truncateBundleFlag U))
    (last : let j := (Fin.last k).castLE hk
      let hj : A.lambda j ≤ k + 1 := (Nat.sub_le ..).trans (Nat.le_succ k)
      ∃ g : U.obj (Fin.last (k + 1)) ⟶ stepBound A hA F f U j hj,
        g ≫ stepBoundIncl A hA F f U j hj = U.incl (Fin.last (k + 1))) :
    IsPartialIncidenceFlag A hA F f hk U := by
  intro i
  exact Fin.lastCases last (fun j => h j) i

end TasepSchubert.Tower
