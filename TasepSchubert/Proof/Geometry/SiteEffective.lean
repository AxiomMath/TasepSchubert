/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.EffectiveIncidence
public import TasepSchubert.Proof.Geometry.FlagPolynomialLift
import TasepSchubert.Bridge.ChernOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Effectivity of the site coefficients in Section 6.1

At each site the coefficient of `t^k` is the convolution of the Chern families for the two
site bundles. All terms are compositions of Chern operators of generated bundles. After
multiplication over the sites, capping with the incidence class and pushing to the one-flag
base therefore preserves effectivity.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge FlagInputs
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)

/-- The fixed-degree contribution at a site in the spectral pushforward. -/
def siteChernCoefficient {R : Type*} [Semiring R] (C D : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), C i * D (k - i)

/-- This finite sum is the indicated coefficient of the product of the two Chern series. -/
theorem coeff_mul_siteChernSeries {R : Type*} [Semiring R] (C D : ℕ → R) (k : ℕ) :
    (PowerSeries.mk C * PowerSeries.mk D).coeff k = siteChernCoefficient C D k := by
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, siteChernCoefficient]

/-- Every coefficient of a generated bundle's canonical Chern family preserves effectivity,
including those above the rank (which vanish). -/
theorem chernTotal_effective (hd : ChernDegeneracyInput.{0}) {Y : Scheme} [IsNoetherian Y]
    (s : Y ⟶ Point) [LocallyOfFiniteType s] (F : Y.Modules) (r : ℕ) [FinLocFreeOfRank F r]
    (hg : IsGloballyGenerated F) (i : ℕ) {a : Chow.Group Y} (ha : IsEffective a) :
    IsEffective (chernTotal (fieldChowSituation ℂ) s F r i a) := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  by_cases h : i ≤ r
  · exact hd.isEffective s ((hasRank_iff F r).mpr inferInstance) hg
      (isChernFamily_chernTotal ℂ s F r) h ha
  · rw [chernTotal_of_gt _ _ _ _ (Nat.lt_of_not_ge h)]
    exact effective_zero Y

/-- A product of independently chosen effective Chern operators preserves an effective class. -/
private theorem ofFn_prod_effective {Y : Scheme} [IsNoetherian Y] {n : ℕ}
    (c : Fin n → AddMonoid.End (Chow.Group Y))
    (hc : ∀ j a, IsEffective a → IsEffective (c j a)) (a : Chow.Group Y) (ha : IsEffective a) :
    IsEffective ((List.ofFn c).prod a) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact hc 0 _ (ih _ (fun j => hc j.succ))

/-- The coefficient by site degrees of (spectral-push) is effective when evaluated on
the generated incidence dual and the two generated bundles at each site. -/
theorem effective_spectralPush_coefficient (hd : ChernDegeneracyInput.{0}) {Y S : Scheme}
    [IsNoetherian Y] [IsNoetherian S] [IsIntegral S] (s : S ⟶ Point) [LocallyOfFiniteType s]
    (p : Y ⟶ S) [IsProper p] {pull : Chow.Group S →+ Chow.Group Y}
    {push : Chow.Group Y →+ Chow.Group S} (hp : IsIntegralPreimagePullback p pull)
    (hs : IsProperPushforwardOperator s p push) (A : Y.Modules) (r : ℕ) (hr : HasRank A r)
    (hA : IsGloballyGenerated (dualSheaf A)) {n : ℕ} (U V : Fin n → Y.Modules)
    (a b : Fin n → ℕ) [∀ c, FinLocFreeOfRank (U c) (a c)]
    [∀ c, FinLocFreeOfRank (V c) (b c)]
    (hU : ∀ c, IsGloballyGenerated (U c)) (hV : ∀ c, IsGloballyGenerated (V c))
    (γ : Fin n →₀ ℕ) :
    let t := p ≫ s
    let C c := chernTotal (fieldChowSituation ℂ) t (U c) (a c)
    let D c := chernTotal (fieldChowSituation ℂ) t (V c) (b c)
    IsEffective (push (dualTopChern t A r hr (((List.ofFn fun c =>
      siteChernCoefficient (C c) (D c) (γ c)).prod) (pull (fundamental S))))) := by
  dsimp only
  apply hs.isEffective s p
  apply dualTopChern_effective hd _ hr hA
  apply ofFn_prod_effective _ _ _ (effective_pull_fundamental p hp)
  intro c x hx
  let C := chernTotal (fieldChowSituation ℂ) (p ≫ s) (U c) (a c)
  let D := chernTotal (fieldChowSituation ℂ) (p ≫ s) (V c) (b c)
  change IsEffective ((∑ i ∈ Finset.range (γ c + 1), C i * D (γ c - i)) x)
  have h : (∑ i ∈ Finset.range (γ c + 1), C i * D (γ c - i)) x =
      ∑ i ∈ Finset.range (γ c + 1), C i (D (γ c - i) x) := AddMonoidHom.finsetSum_apply ..
  rw [h]
  exact effective_sum _ _ fun i _ => chernTotal_effective hd _ _ _ (hU c) i
    (chernTotal_effective hd _ _ _ (hV c) _ hx)

end TasepSchubert.Geometry
