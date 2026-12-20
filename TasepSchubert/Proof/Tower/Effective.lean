/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TasepSchubert.Proof.Chow.Generators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyFinsupp.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TasepSchubert.Definitions

/-!
# Effectivity in the projective tower argument

The cycle map has nonnegative multiplicities. For Chern operators of generated bundles, apply
the cited determinantal formula to the integral components of an effective representative and
add the resulting fundamental cycles with their original coefficients.
-/

public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow Function.locallyFinsuppWithin

universe u

/-- Cycle pushforward preserves coefficientwise nonnegativity. -/
private theorem cycle_map_nonnegative {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (D : AlgebraicCycle X ℤ) (hD : ∀ x, 0 ≤ D x) (y : Y) :
    0 ≤ (D.map f Order.height Order.height) y := by
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  exact finsum_nonneg fun x => finsum_nonneg fun _ => mul_nonneg (hD x) (Int.natCast_nonneg _)

namespace Chow

/-- Any proper pushforward operator, once defined on Chow groups, preserves effectivity. -/
theorem IsProperPushforwardOperator.isEffective {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType s] (f : X ⟶ Y) [IsProper f] {push : Chow.Group X →+ Chow.Group Y}
    (hpush : IsProperPushforwardOperator s f push) {a : Chow.Group X} (ha : IsEffective a) :
    IsEffective (push a) := by
  obtain ⟨D, hD, rfl⟩ := ha
  exact ⟨D.map f Order.height Order.height, cycle_map_nonnegative f D hD, (hpush D).symm⟩

/-- The zero class is effective. -/
theorem effective_zero (X : Scheme.{u}) [IsNoetherian X] :
    IsEffective (0 : Chow.Group X) :=
  ⟨0, by simp, map_zero _⟩

/-- A nonnegative multiple of an effective class is effective. -/
private theorem effective_zsmul {X : Scheme.{u}} [IsNoetherian X]
    {a : Chow.Group X} {k : ℤ} (hk : 0 ≤ k) (ha : IsEffective a) : IsEffective (k • a) := by
  obtain ⟨D, hD, rfl⟩ := ha
  refine ⟨k • D, fun x => ?_, map_zsmul _ _ _⟩
  simpa only [coe_zsmul, Pi.smul_apply, Int.zsmul_eq_mul] using mul_nonneg hk (hD x)

/-- A finite sum of effective classes is effective. -/
theorem effective_sum {X : Scheme.{u}} [IsNoetherian X] {ι : Type*}
    (t : Finset ι) (a : ι → Chow.Group X) (ha : ∀ i ∈ t, IsEffective (a i)) :
    IsEffective (∑ i ∈ t, a i) := by
  classical
  have hw : ∀ i : t, ∃ D : AlgebraicCycle X ℤ, (∀ x, 0 ≤ D x) ∧ cycleClass D = a i :=
    fun i => ha i i.property
  choose D hD hclass using hw
  refine ⟨∑ i : t, D i, fun x => ?_, ?_⟩
  · rw [coe_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => hD i x
  · rw [map_sum, ← Finset.sum_attach t a]
    exact Finset.sum_congr rfl fun i _ => hclass i

/-- An additive operator that takes every integral subvariety class to an effective class
preserves effectivity. -/
private theorem effective_of_generators {X : Scheme.{u}} [IsNoetherian X]
    (T : AddMonoid.End (Chow.Group X))
    (hT : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsIntegral Z] [IsClosedImmersion i],
      IsEffective (T (subvarietyClass i))) {a : Chow.Group X} (ha : IsEffective a) :
    IsEffective (T a) := by
  classical
  have hsingle (x : X) : IsEffective (T (cycleClass (single x 1))) := by
    obtain ⟨Z, i, hZ, hi, hx⟩ := exists_closed_generic x
    have hclass : subvarietyClass i = cycleClass (single x 1) := by
      rw [subvarietyClass, hx]
    rw [← hclass]
    exact hT i
  obtain ⟨D, hD, rfl⟩ := ha
  let t := D.finite_support.toFinset
  have hdecomp := cycle_eq_sum_single D
  have happ : T (cycleClass D) = ∑ x ∈ t, D x • T (cycleClass (single x 1)) := by
    calc
      T (cycleClass D) = T (cycleClass (∑ x ∈ t, D x • single x 1)) :=
        congrArg (fun E => T (cycleClass E)) hdecomp
      _ = _ := by simp only [map_sum, map_zsmul]
  rw [happ]
  exact effective_sum _ _ fun x _ => effective_zsmul (hD x) (hsingle x)

/-- The multiplicities of a fundamental cycle are nonnegative lengths. -/
private theorem fundamental_cycle_nonnegative {X : Scheme.{u}} {D : AlgebraicCycle X ℤ}
    (hD : IsFundamentalCycle D) (x : X) : 0 ≤ D x := by
  by_cases hx : x ∈ genericPoints X
  · obtain ⟨n, _, hn⟩ := (hD x).1 hx
    rw [hn]
    exact Int.natCast_nonneg n
  · rw [(hD x).2 hx]

end Chow

/-- For a supplied Chern family, the determinantal formula gives effectivity in every degree
up to the rank, without choosing a new family. -/
theorem ChernDegeneracyInput.isEffective (hDeg : ChernDegeneracyInput.{u})
    {K : Type u} [Field K] [Infinite K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    {F : X.Modules} {r : ℕ} (hF : HasRank F r) (hgen : IsGloballyGenerated F)
    {C : ℕ → AddMonoid.End (Chow.Group X)} (hC : IsChernFamily s F r C)
    {j : ℕ} (hj : j ≤ r) {a : Chow.Group X} (ha : IsEffective a) : IsEffective (C j a) := by
  by_cases hj₀ : j = 0
  · subst j
    rw [hC.choose_spec.2.1]
    exact ha
  refine effective_of_generators (C j) ?_ ha
  intro Z i hZ hi
  obtain ⟨_, I, D, _, hD, _, hclass⟩ :=
    hDeg s F r hF hgen C hC i j (Nat.pos_of_ne_zero hj₀) hj
  rw [hclass]
  exact ⟨_, cycle_map_nonnegative ((I.comap i).subschemeι ≫ i) D
    (fundamental_cycle_nonnegative hD), rfl⟩

/-- Lemma 4.3, using Fulton's Chern-operator construction and the determinantal cycle formula
on the components of an effective representative. -/
@[tasep_schubert "lem_effect_from_fulton"]
theorem lem_effect_of_inputs (hChern : ChernOperatorsInput.{0})
    (hDeg : ChernDegeneracyInput.{0}) {X : Scheme} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] (_hX : Chow.IsProjectiveMorphism s)
    (F : X.Modules) (r : ℕ) (hF : HasRank F r) (hgen : IsGloballyGenerated F) :
    ∃ C : ℕ → AddMonoid.End (Chow.Group X), IsChernFamily s F r C ∧
      ∀ (j : ℕ) (a : Chow.Group X), IsEffective a → IsEffective (C j a) := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨C, hC, hvanish⟩ := hChern s F r hF
  refine ⟨C, hC, ?_⟩
  intro j a ha
  by_cases hj : j ≤ r
  · exact hDeg.isEffective s hF hgen hC hj ha
  · rw [hvanish j (Nat.lt_of_not_ge hj)]
    exact effective_zero X

end TasepSchubert
