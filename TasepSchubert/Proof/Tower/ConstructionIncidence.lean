/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.BoundTransport
public import TasepSchubert.Proof.Tower.ConstructionStages
public import TasepSchubert.Proof.Tower.PartialRepresentation

/-!
# Representing the next incidence equation

The previous partial incidence scheme already represents the prefix. The new incidence
means that the last test inclusion factors through the new bound. After identifying that
bound with the pulled-back universal bound, the one-step extension represents the new choice.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow
open Stacks.Algebraization (pullbackObjFactorIso)

local notation "pb" => Scheme.Modules.pullback

universe u

variable {n m r : ℕ} {S Y P : Scheme.{u}} {E : S.Modules}
  (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) {v : Y ⟶ S}
  (W : BundleFlag ((pb v).obj (shiftBundle E m)) r) (p : P ⟶ Y) (hr : r + 1 ≤ m)

local notation "J" => Fin.castLE hr (Fin.last r)
local notation "hJ" => Nat.sub_le r (A.d J)
local notation "B" => stepBound A hA F v W J hJ
local notation "b" => stepBoundIncl A hA F v W J hJ

/-- The projective bundle step represents the next incidence equation over the prefix. -/
theorem representsPartialIncidence_step [Mono b]
    (a : W.obj (Fin.last r) ⟶ B) [Mono a]
    (hab : a ≫ b = W.incl (Fin.last r)) (ha : IsVectorBundle (cokernel a))
    (hb : IsVectorBundle (cokernel b)) {L : P.Modules}
    (j : L ⟶ (pb p).obj (cokernel a)) (hp : IsProjectiveBundleOfLines p (cokernel a) j)
    (hW : RepresentsPartialIncidence A hA F (Nat.le_of_succ_le hr) v W)
    (U : BundleFlag ((pb (p ≫ v)).obj (shiftBundle E m)) (r + 1))
    (hU : IsStepFlag W p a b j U) : RepresentsPartialIncidence A hA F hr (p ≫ v) U := by
  constructor
  · apply isPartialIncidenceFlag_succ A hA F
      (partialIncidence_of_lift A hA F W (truncateBundleFlag U) p hW.1 hU.prefix_lift)
    obtain ⟨h, he⟩ := hU.prefix_lift
    obtain ⟨e, he⟩ := he (stepShiftIndex A J hJ)
    obtain ⟨θ, hθ⟩ := exists_boundIso A hA F W (truncateBundleFlag U) p h J hJ e he
    obtain ⟨d, hd⟩ := hU.last_iso
    change ∃ k : U.obj (Fin.last (r + 1)) ⟶
        stepBound A hA F (p ≫ v) (truncateBundleFlag U) J hJ,
      k ≫ stepBoundIncl A hA F (p ≫ v) (truncateBundleFlag U) J hJ = U.incl _
    refine ⟨d.hom ≫ inverseImageLine ((pb p).map (cokernel.π a)) j ≫ θ.inv, ?_⟩
    rw [← hθ, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← hd]
    change _ = d.hom ≫ inverseImageLine ((pb p).map (cokernel.π a)) j ≫ (pb p).map b ≫
      (Scheme.Modules.pullbackComp p v).hom.app (shiftBundle E m)
    have hh : (pullbackObjFactorIso (shiftBundle E m) p h).hom =
        (Scheme.Modules.pullbackComp p v).hom.app (shiftBundle E m) := by
      simp [pullbackObjFactorIso, Stacks.Algebraization.pullbackFactorIso,
        Scheme.Modules.pullbackCongr]
    rw [hh]
  · intro T f U' hU'
    refine existsUnique_stepFlag_lift W p a b j hU hp hab ha hb
      (hW.2 T f (truncateBundleFlag U') (hU'.truncate A hA F)) ?_
    intro g hg hg'
    obtain ⟨_, he⟩ := hg'
    obtain ⟨e, he⟩ := he (stepShiftIndex A J hJ)
    obtain ⟨θ, hθ⟩ := exists_boundIso A hA F W (truncateBundleFlag U') g hg J hJ e he
    obtain ⟨d, hd⟩ := hU' (Fin.last r)
    refine ⟨d ≫ θ.hom, ?_⟩
    exact (Category.assoc d θ.hom _).trans ((congrArg (d ≫ ·) hθ).trans hd)

end TasepSchubert.Tower
