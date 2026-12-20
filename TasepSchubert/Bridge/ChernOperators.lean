/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Bridge.Segre
public import TasepSchubert.Definitions

/-!
# Chern operators and their rank bound

Write the first power beyond the hyperplane basis in basis coordinates. Applying further powers
and pushing down gives a recurrence for the Segre operations. Its coefficients, in reverse order,
form a polynomial right inverse of the Segre series. This is the unique series inverse, so its
coefficients give the Chern operators and they vanish above the rank.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.Chow (fieldChowSituation bundle bundleProj)

universe u

private theorem pow_end_apply {M : Type*} [AddCommGroup M] (h : AddMonoid.End M)
    (i j : ℕ) (a : M) : (h ^ (i + j)) a = (h ^ i) ((h ^ j) a) := by
  rw [pow_add]
  rfl

/-- A hyperplane basis, together with vanishing and normalization of the lower moments,
implies that the inverse Segre series is a polynomial of degree at most the rank. -/
theorem inverseSeries_bounded {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (H : AddMonoid.End B) (f : A →+ B) (g : B →+ A)
    (e : (Fin (n + 1) → A) ≃+ B) (he : ∀ v, e v = ∑ i, (H ^ i.val) (f (v i)))
    (hlo : ∀ (i : ℕ), i < n → ∀ a, g ((H ^ i) (f a)) = 0)
    (top : ∀ a, g ((H ^ n) (f a)) = a) :
    let seg (q : ℕ) : AddMonoid.End A := g.comp ((H ^ (n + q)).comp f)
    ∃ G : PowerSeries (AddMonoid.End A), G * PowerSeries.mk seg = 1 ∧
      G.coeff 0 = 1 ∧ ∀ q, n + 1 < q → G.coeff q = 0 := by
  classical
  intro seg
  let F := PowerSeries.mk seg
  let v := e.symm.toAddMonoidHom.comp ((H ^ (n + 1)).comp f)
  let d (i : Fin (n + 1)) : AddMonoid.End A :=
    (Pi.evalAddMonoidHom (fun _ : Fin (n + 1) => A) i).comp v
  have hd (a : A) : (H ^ (n + 1)) (f a) = ∑ i, (H ^ i.val) (f (d i a)) :=
    (e.apply_symm_apply _).symm.trans (he _)
  have hF : F.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [F]
    rw [PowerSeries.coeff_mk]
    ext a
    exact top a
  let G : PowerSeries (AddMonoid.End A) := 1 - ∑ i : Fin (n + 1),
    PowerSeries.C (d i) * PowerSeries.X ^ (n + 1 - i.val)
  have hcoeff (k : ℕ) : G.coeff k = (1 : PowerSeries (AddMonoid.End A)).coeff k -
      ∑ i : Fin (n + 1), (if k = n + 1 - i.val then d i else 0) := by
    dsimp only [G]
    rw [map_sub, map_sum]
    simp only [PowerSeries.coeff_C_mul_X_pow]
  have hG0 : G.coeff 0 = 1 := by
    rw [hcoeff, Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.isLt; omega), sub_zero]
    simp
  have hFG : F * G = 1 := by
    ext1 k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hF,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hG0, one_mul]
      simp
    | succ q =>
      dsimp only [G]
      rw [mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum]
      simp only [← mul_assoc, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C,
        PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      apply sub_eq_zero.mpr
      ext a
      have sum_apply (u : Fin (n + 1) → AddMonoid.End A) : (∑ i, u i) a = ∑ i, u i a :=
        AddMonoidHom.finsetSum_apply _ _ _
      rw [sum_apply]
      simp only [F, PowerSeries.coeff_mk]
      change g ((H ^ (n + (q + 1))) (f a)) = _
      rw [show n + (q + 1) = q + (n + 1) by omega, pow_end_apply, hd, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      rw [← pow_end_apply]
      split_ifs with h
      · change g ((H ^ (q + i.val)) (f (d i a))) =
          g ((H ^ (n + (q + 1 - (n + 1 - i.val)))) (f (d i a)))
        congr 3
        omega
      · exact hlo _ (by omega) _
  refine ⟨G, ?_, hG0, fun q hq => ?_⟩
  · have h := PowerSeries.invOfUnit_mul F 1 hF
    have h' : G = F.invOfUnit 1 := by
      calc G = (F.invOfUnit 1 * F) * G := by rw [h, one_mul]
        _ = F.invOfUnit 1 := by rw [mul_assoc, hFG, mul_one]
    rw [h']
    exact h
  · rw [hcoeff, Finset.sum_eq_zero fun i _ => ite_eq_right (by omega), sub_zero]
    simp [PowerSeries.coeff_one, show q ≠ 0 by omega]

/-- Fulton's Chern operators exist on the project's Chow groups and vanish above the rank. -/
theorem chernOperatorsInput : ChernOperatorsInput.{u} := by
  intro K _ S _ s _ E r hE
  classical
  cases r with
  | zero =>
    let U : PowerSeries (AddMonoid.End (Chow.Group S)) := 1
    let seq (i : ℕ) := U.coeff i
    have hseq (i : ℕ) : seq i = if i = 0 then 1 else 0 := PowerSeries.coeff_one _
    refine ⟨seq, ⟨seq, fun q => ⟨hE, by simp [hseq]⟩, ?_, ?_⟩, ?_⟩
    · simp [hseq]
    · intro k
      have h := congrArg (PowerSeries.coeff k) (one_mul U)
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      exact h.trans (hseq k)
    · intro q h
      simp [hseq, h.ne']
  | succ n =>
    have hr := (hasRank_iff E (n + 1)).mp hE
    have := finLocFree_of_rank hr
    let G := dualSheaf E
    have hrG := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf E
      (n + 1) hr
    have hG : FinLocFree G := finLocFree_of_rank hrG
    let p := bundleProj G
    let L := dualSheaf (Stacks.Chow.bundleTwist G)
    let j := lineIncl E
    have hp : Chow.IsProjectiveBundleOfLines p E j := isProjectiveBundleOfLines_lineIncl E
    obtain ⟨hpp, hsm, hd, ht⟩ := projectiveTower_of_lines hp n hE
    have : IsLocallyNoetherian (bundle G) := LocallyOfFiniteType.isLocallyNoetherian p
    have : CompactSpace ↥(bundle G) := QuasiCompact.compactSpace_of_compactSpace p
    have : AlgebraicGeometry.IsNoetherian (bundle G) := { }
    let C := fieldChowSituation K
    let t : S ⟶ C.S := s
    have : LocallyOfFiniteType t := ‹LocallyOfFiniteType s›
    have : Invertible L := invertible_of_hasRank hp.2.1.2.1
    have := Stacks.Chow.GenuineChern.isInvertible_dualSheaf L
    let H := firstChernTotal C (p ≫ t) (dualSheaf L)
    let c := firstChernTotal C (p ≫ t) L
    have hsign : H = -c := firstChernTotal_dual C (p ≫ t) L
    let f := pullTotal C t p n hd
    let g := properPushTotal C t p
    let e := AddEquiv.ofBijective _ (hyperplaneMap_bijective C t p n hd (dualSheaf L) ht)
    obtain ⟨D, hD, h0, hdeg⟩ := inverseSeries_bounded n H f g e
      (hyperplaneMap_apply C t p n hd (dualSheaf L))
      (pushTotal_pow_pullTotal_of_lt C t p n hd (dualSheaf L))
      (pushTotal_pow_pullTotal_self C t p n hd (dualSheaf L) ht)
    refine ⟨fun q => D.coeff q, ⟨segreFromLines K t p n hd (L := L),
      isSegreOperator_segreFromLines K t p n hd hp hE ht, h0, ?_⟩, hdeg⟩
    intro k
    rw [hsign] at hD
    change D * PowerSeries.mk (segreFromLines K t p n hd (L := L)) = 1 at hD
    have h := congrArg (PowerSeries.coeff k) hD
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_one] using h

end TasepSchubert.Bridge
