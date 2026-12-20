/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import TasepSchubert.Proof.Chow.Generators
import TasepSchubert.Proof.Chow.IntegralPreimages

/-!
# Testing Chow operators on a closed cover

Every point cycle lifts along a closed immersion whose image contains the point: pushing the
lift neither changes its dimension nor introduces a residue field multiplicity. Thus agreement
after pushforward from a covering family suffices, even without disjointness of the images.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Function.locallyFinsuppWithin

universe u

/-- Pushforwards from a jointly surjective family of closed immersions jointly detect equality
of additive maps out of the total Chow group. -/
theorem hom_ext_closedCover {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    {ι : Type*} {Y : ι → Scheme.{u}} [∀ j, IsNoetherian (Y j)]
    (i : ∀ j, Y j ⟶ X) [∀ j, IsClosedImmersion (i j)]
    (hcov : ∀ x : X, ∃ j, x ∈ Set.range (i j)) (push : ∀ j, Group (Y j) →+ Group X)
    (hp : ∀ j, IsProperPushforwardOperator s (i j) (push j))
    {A : Type*} [AddCommGroup A] {f g : Group X →+ A}
    (h : ∀ j a, f (push j a) = g (push j a)) : f = g := by
  classical
  apply hom_ext_subvarieties
  intro Z k _ _
  obtain ⟨j, y, hy⟩ := hcov (k (genericPoint Z))
  have he := h j (cycleClass (single y 1))
  rwa [hp j, map_single_closedImmersion, hy] at he

end TasepSchubert.Chow
