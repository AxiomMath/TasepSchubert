/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Bridge.ChernAction
public import TasepSchubert.Bridge.FlatPullback
import TasepSchubert.Proof.Chow.TowerOperators

/-!
# Fulton's Chern identities

Compare the witnesses of `ChernIdentitiesInput` with the Stacks operators, then apply their
identities on total Chow homology.
-/

public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (fieldChowSituation)

universe u

/-- Fulton's commutativity, proper and flat naturality, and Whitney for any valid witnesses. -/
theorem chernIdentitiesInput : ChernIdentitiesInput.{u} := by
  intro K _ Y _ s _
  let C := fieldChowSituation K
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F A B hA hB i j
    let := (isVectorBundle_iff E).mp hA.1
    let := (isVectorBundle_iff F).mp hB.1
    rw [eq_moduleChernTotal_of_isGradedChernAction K s hA,
      eq_moduleChernTotal_of_isGradedChernAction K s hB]
    exact moduleChernTotal_commute C s E F i j
  · intro X _ f _ E A B push hA hB hp j a
    let := (isVectorBundle_iff E).mp hA.1
    let := (isVectorBundle_iff _).mp hB.1
    rw [eq_moduleChernTotal_of_isGradedChernAction K s hA,
      eq_moduleChernTotal_of_isGradedChernAction K (f ≫ s) hB,
      hp.unique (isProperPushforwardOperator_properPushTotal f K s)]
    exact moduleChernTotal_properPush C s f E j a
  · intro X _ f _ E A B pull hA hB hd hp j a
    obtain ⟨d, hd⟩ := hd
    let := (isVectorBundle_iff E).mp hA.1
    let := (isVectorBundle_iff _).mp hB.1
    have := hp.1
    have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f s
    have hrel := relativeDimension_of_genericHeights f d hd
    rw [eq_moduleChernTotal_of_isGradedChernAction K s hA,
      eq_moduleChernTotal_of_isGradedChernAction K (f ≫ s) hB,
      flatPullbackOperator_eq_totalMap K s f d hrel pull hp]
    exact (moduleChernTotal_flatPull C s f d hrel E j a).symm
  · intro S A B D hS hA hB hD k
    let := (isVectorBundle_iff _).mp hA.1
    let := (isVectorBundle_iff _).mp hB.1
    let := (isVectorBundle_iff _).mp hD.1
    rw [eq_moduleChernTotal_of_isGradedChernAction K s hA,
      eq_moduleChernTotal_of_isGradedChernAction K s hB,
      eq_moduleChernTotal_of_isGradedChernAction K s hD]
    exact moduleChernTotal_whitney C s S hS k

end TasepSchubert.Bridge
