/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Bond
public import TasepSchubert.Proof.Exchange.Normalization
import TasepSchubert.Attr
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Semilinear scattering operators

A bond operator is a linear local update followed (on its right) by the transposition of
its two site parameters. This makes the scalar Yang–Baxter and inversion equations into
ordinary braid and involution relations in the monoid of endomorphisms of vectors.
-/

@[expose] public section

open MvPolynomial

namespace TasepSchubert.Exchange

variable {n : ℕ}

/-- Weight vectors with rational site dependence. -/
abbrev SpectralVector (n : ℕ) := Equiv.Perm (Fin n) → SiteFraction n

local notation "ι" => algebraMap (SitePoly n) (SiteFraction n)

/-- The first label parameter as an element of the site fraction field. -/
noncomputable def labelX (i : Fin n) : SiteFraction n := ι (C (xVar (i.val + 1)))

/-- The second label parameter as an element of the site fraction field. -/
noncomputable def labelV (i : Fin n) : SiteFraction n := ι (C (vVar n (i.val + 1)))

/-- A site parameter as an element of the site fraction field. -/
noncomputable def siteT (i : Fin n) : SiteFraction n := ι (X i)

/-- Entrywise site-variable relabeling of a weight vector. -/
noncomputable def coefficientOp (s : Equiv.Perm (Fin n)) : Function.End (SpectralVector n) :=
  fun F w => fractionRename s (F w)

/-- Relabel the positions occupied by particles in each entry of a weight vector. -/
def stateOp (s : Equiv.Perm (Fin n)) : Function.End (SpectralVector n) :=
  fun F w => F (s.trans w)

/-- Simultaneously relabel sites in the coefficient and in the state. -/
noncomputable def rotateOp (s : Equiv.Perm (Fin n)) : Function.End (SpectralVector n) :=
  stateOp s * coefficientOp s

/-- The bond update at sites `i,j` using the parameters of sites `a,b`. -/
noncomputable def localOp (i j a b : Fin n) : Function.End (SpectralVector n) :=
  bondUpdate labelX labelV (siteT a) (siteT b) i j

/-- One semilinear exchange at a bond. -/
noncomputable def bondOp (i j : Fin n) : Function.End (SpectralVector n) :=
  localOp i j i j * coefficientOp (Equiv.swap i j)

/-- The constant coefficient proves that the first linear denominator factor is nonzero. -/
theorem one_add_labelX_siteT_ne_zero (l a : Fin n) : 1 + labelX l * siteT a ≠ 0 := by
  rw [labelX, siteT, ← map_mul, ← map_one ι, ← map_add]
  intro h
  have h' := (IsFractionRing.injective (SitePoly n) (SiteFraction n)) (h.trans (map_zero ι).symm)
  simpa using congrArg constantCoeff h'

/-- The constant coefficient proves that the second linear denominator factor is nonzero. -/
theorem one_sub_labelV_siteT_ne_zero (l a : Fin n) : 1 - labelV l * siteT a ≠ 0 := by
  rw [labelV, siteT, ← map_mul, ← map_one ι, ← map_sub]
  intro h
  have h' := (IsFractionRing.injective (SitePoly n) (SiteFraction n)) (h.trans (map_zero ι).symm)
  simpa using congrArg constantCoeff h'

/-- Parameter relabelings form a monoid action. -/
theorem coefficientOp_mul (s t : Equiv.Perm (Fin n)) :
    coefficientOp s * coefficientOp t = coefficientOp (s * t) := by
  funext F w
  exact (fractionRename_mul s t (F w)).symm

/-- The identity permutation acts trivially on the coefficients. -/
@[simp] theorem coefficientOp_one : coefficientOp (1 : Equiv.Perm (Fin n)) = 1 := by
  funext F w
  exact fractionRename_refl _

/-- State relabelings form a monoid action. -/
theorem stateOp_mul (s t : Equiv.Perm (Fin n)) : stateOp s * stateOp t = stateOp (s * t) := by
  funext F w
  rfl

/-- Coefficient and state relabeling act on different parts of the vector. -/
theorem coefficientOp_stateOp (s t : Equiv.Perm (Fin n)) :
    coefficientOp s * stateOp t = stateOp t * coefficientOp s := rfl

/-- Parameter relabeling transports the parameters used by a local linear update. -/
theorem coefficientOp_localOp (s : Equiv.Perm (Fin n)) (i j a b : Fin n) :
    coefficientOp s * localOp i j a b = localOp i j (s a) (s b) * coefficientOp s := by
  funext F w
  have hx : fractionRename s ∘ labelX = labelX := by
    funext l
    simp only [Function.comp_apply, labelX, fractionRename_algebraMap, rename_C]
  have hv : fractionRename s ∘ labelV = labelV := by
    funext l
    simp only [Function.comp_apply, labelV, fractionRename_algebraMap, rename_C]
  have ht (k : Fin n) : fractionRename s (siteT k) = siteT (s k) := by
    simp only [siteT, fractionRename_algebraMap, rename_X]
  change fractionRename s (bondUpdate labelX labelV (siteT a) (siteT b) i j F w) =
    bondUpdate labelX labelV (siteT (s a)) (siteT (s b)) i j (fractionRename s ∘ F) w
  simpa only [hx, hv, ht] using map_bondUpdate (fractionRename s) labelX labelV
    (siteT a) (siteT b) i j F w

/-- State relabeling transports the sites acted on by a local linear update. -/
theorem stateOp_localOp (s : Equiv.Perm (Fin n)) (i j a b : Fin n) :
    stateOp s * localOp i j a b = localOp (s i) (s j) a b * stateOp s := by
  funext F w
  change bondUpdate labelX labelV (siteT a) (siteT b) i j F (s.trans w) =
    bondUpdate labelX labelV (siteT a) (siteT b) (s i) (s j) (fun u => F (s.trans u)) w
  simpa only [Equiv.symm_apply_apply] using
    (bondUpdate_trans s labelX labelV (siteT a) (siteT b) (s i) (s j) F w).symm

/-- Passing a relabeling past the first factor of a product. -/
private theorem coefficientOp_localOp_assoc (s : Equiv.Perm (Fin n)) (i j a b : Fin n)
    (f : Function.End (SpectralVector n)) :
    coefficientOp s * (localOp i j a b * f) =
      localOp i j (s a) (s b) * (coefficientOp s * f) := by
  rw [← mul_assoc, coefficientOp_localOp, mul_assoc]

/-- Semilinear exchange is an involution at each bond. -/
theorem bondOp_square (i j : Fin n) : bondOp i j * bondOp i j = 1 := by
  simp only [bondOp, mul_assoc, coefficientOp_localOp_assoc, coefficientOp_mul,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_mul_self, coefficientOp_one, mul_one]
  funext F
  exact bondUpdate_inverse labelX labelV _ _ i j F
    (fun l => ⟨one_add_labelX_siteT_ne_zero l i, one_add_labelX_siteT_ne_zero l j⟩)
    (fun l => ⟨one_sub_labelV_siteT_ne_zero l i, one_sub_labelV_siteT_ne_zero l j⟩)

/-- Semilinear exchanges at disjoint bonds commute. -/
theorem bondOp_far (i j k l : Fin n) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (bondOp i j) (bondOp k l) := by
  have hcomm := Equiv.mul_swap_eq_swap_mul (Equiv.swap i j) k l
  rw [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm] at hcomm
  have hloc : localOp i j i j * localOp k l k l = localOp k l k l * localOp i j i j := by
    funext F
    exact bondUpdate_far labelX labelV _ _ _ _ _ _ _ _ hik hil hjk hjl F
  change bondOp i j * bondOp k l = bondOp k l * bondOp i j
  simp only [bondOp, mul_assoc, coefficientOp_localOp_assoc, coefficientOp_mul,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm, Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl, hcomm]
  rw [← mul_assoc, hloc, mul_assoc]

/-- The ordinary braid relation for semilinear operators on three distinct sites. -/
@[tasep_schubert "lem_exchange_local_braid"]
theorem bondOp_braid (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    bondOp j k * bondOp i j * bondOp j k = bondOp i j * bondOp j k * bondOp i j := by
  have hs₁ : Equiv.swap j k * Equiv.swap i j * Equiv.swap j k = Equiv.swap i k := by
    rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap j k) i j, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hij hik, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hs₂ : Equiv.swap i j * Equiv.swap j k * Equiv.swap i j = Equiv.swap i k := by
    rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap i j) j k, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hl : localOp j k j k * (localOp i j i k * localOp j k i j) =
      localOp i j i j * (localOp j k i k * localOp i j j k) := by
    funext F
    exact bondUpdate_braid labelX labelV _ _ _ i j k F hij hjk hik
      (fun l => ⟨one_add_labelX_siteT_ne_zero l i, one_add_labelX_siteT_ne_zero l j,
        one_add_labelX_siteT_ne_zero l k⟩)
      (fun l => ⟨one_sub_labelV_siteT_ne_zero l i, one_sub_labelV_siteT_ne_zero l j,
        one_sub_labelV_siteT_ne_zero l k⟩)
  simp only [bondOp, mul_assoc, coefficientOp_localOp_assoc, coefficientOp_mul,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    hs₁, hs₂]
  rw [← mul_assoc (localOp i j i k), ← mul_assoc (localOp j k j k), hl, mul_assoc,
    mul_assoc]

/-- Simultaneously relabeling the states and the parameters transports the bond operator. -/
theorem rotateOp_bondOp (s : Equiv.Perm (Fin n)) (i j : Fin n) :
    rotateOp s * bondOp i j = bondOp (s i) (s j) * rotateOp s := by
  simp only [rotateOp, bondOp, mul_assoc, coefficientOp_localOp_assoc, coefficientOp_mul,
    Equiv.mul_swap_eq_swap_mul s i j]
  rw [← mul_assoc (stateOp s), stateOp_localOp, mul_assoc, ← coefficientOp_mul,
    ← mul_assoc (coefficientOp _), coefficientOp_stateOp, mul_assoc]

/-- Simultaneous rotations compose. -/
theorem rotateOp_mul (s t : Equiv.Perm (Fin n)) : rotateOp s * rotateOp t = rotateOp (s * t) := by
  simp only [rotateOp, mul_assoc]
  rw [← mul_assoc (coefficientOp s), coefficientOp_stateOp, mul_assoc, coefficientOp_mul,
    ← mul_assoc, stateOp_mul]

/-- A fixed point of the semilinear bond satisfies the cleared vector equation at that bond. -/
theorem bondOp_fixed_exchange (F : SpectralVector n) (i : Fin n)
    (hf : bondOp i (nextSite i) F = F) :
    ∀ w, ι (bondDenominator w i) * (F w - fractionRename (Equiv.swap i (nextSite i)) (F w)) =
      ι (X i - X (nextSite i)) *
        (ι (C (incomingRate w i)) * F (swapAdjacent w i) - ι (C (outgoingRate w i)) * F w) := by
  let j := nextSite i
  let s := Equiv.swap i j
  have he : coefficientOp s F = localOp i j j i F := by
    have h := congrArg (coefficientOp s) hf
    change (coefficientOp s * (localOp i j i j * coefficientOp s)) F = coefficientOp s F at h
    simpa only [coefficientOp_localOp_assoc, coefficientOp_mul, s, Equiv.swap_mul_self,
      Equiv.swap_apply_left, Equiv.swap_apply_right, coefficientOp_one, mul_one] using h.symm
  intro w
  have hew := congrFun he w
  have hrate (p h : Fin n) :
      ι (C (particleRate n (p.val + 1) (h.val + 1))) = labelX p + labelV h := by
    simp only [particleRate, jumpRate, vVar, labelX, labelV, map_add]
  have hj : nextSite i = j := rfl
  have hx (l : Fin n) : ι (C (xVar (l.val + 1))) = labelX l := rfl
  have hv (l : Fin n) : ι (C (vVar n (l.val + 1))) = labelV l := rfl
  have ht (k : Fin n) : ι (X k) = siteT k := rfl
  rcases lt_trichotomy (w i) (w j) with hw | hw | hw
  · change fractionRename s (F w) = bondUpdate labelX labelV (siteT j) (siteT i) i j F w at hew
    simp only [bondUpdate, hw, ite_true] at hew
    simp only [bondDenominator, outgoingRate, incomingRate, swapAdjacent, hj,
      Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      min_eq_left hw.le, max_eq_right hw.le, hw, hw.not_gt, ite_true, ite_false, map_zero,
      zero_mul, zero_sub, hrate, map_mul, map_sub, map_add, map_one, hx, hv, ht]
    rw [hew, keepWeight]
    have hd := mul_ne_zero (one_sub_labelV_siteT_ne_zero (w j) i)
      (one_add_labelX_siteT_ne_zero (w i) j)
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hd]
    ring
  · have hij : i = j := w.injective hw
    have hji : nextSite i = i := hj.trans hij.symm
    simp only [hji, Equiv.swap_self, fractionRename_refl, sub_self, map_zero, zero_mul, mul_zero]
  · change fractionRename s (F w) = bondUpdate labelX labelV (siteT j) (siteT i) i j F w at hew
    simp only [bondUpdate, hw, hw.not_gt, ite_true, ite_false] at hew
    rw [one_sub_keepWeight _ _ _ _ (one_add_labelX_siteT_ne_zero _ _)
      (one_sub_labelV_siteT_ne_zero _ _)] at hew
    simp only [bondDenominator, outgoingRate, incomingRate, swapAdjacent, hj,
      Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      min_eq_right hw.le, max_eq_left hw.le, hw, hw.not_gt, ite_true, ite_false, map_zero,
      zero_mul, sub_zero, hrate, map_mul, map_sub, map_add, map_one, hx, hv, ht]
    rw [hew]
    change _ = (siteT i - siteT j) * ((labelX (w j) + labelV (w i)) * F (swapWord i j w))
    have hd := mul_ne_zero (one_sub_labelV_siteT_ne_zero (w i) i)
      (one_add_labelX_siteT_ne_zero (w j) j)
    rw [sub_add_cancel_left, mul_neg, ← mul_assoc, mul_div_cancel₀ _ hd]
    ring

end TasepSchubert.Exchange
