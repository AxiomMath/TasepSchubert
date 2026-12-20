/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Proof.Exchange.Reduction
import TasepSchubert.Attr
import TasepSchubert.Proof.Exchange.StationaryUnique
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Identity normalization of a rational scattering vector

The ascent equations for the identity force its entry divided by the initial site product to
be symmetric. Thus rescaling a vector with nonzero identity entry preserves all its equations.
-/

@[expose] public section

open MvPolynomial

namespace TasepSchubert.Exchange

variable {n : ℕ}

local notation "ι" => algebraMap (SitePoly n) (SiteFraction n)

/-- The identity relabeling fixes rational functions. -/
@[simp] theorem fractionRename_refl (f : SiteFraction n) :
    fractionRename (Equiv.refl _) f = f := by
  have h : fractionRename (Equiv.refl (Fin n)) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (SitePoly n))
    apply RingHom.ext
    intro g
    simp only [RingHom.comp_apply, RingHom.id_apply, fractionRename_algebraMap]
    congr 1
    exact rename_id_apply _
  rw [h, RingHom.id_apply]

/-- Rational relabelings compose in the same order as site permutations. -/
theorem fractionRename_mul (s t : Equiv.Perm (Fin n)) (f : SiteFraction n) :
    fractionRename (s * t) f = fractionRename s (fractionRename t f) := by
  have h : fractionRename (s * t) = (fractionRename s).comp (fractionRename t) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (SitePoly n))
    apply RingHom.ext
    intro g
    simp only [RingHom.comp_apply, fractionRename_algebraMap, rename_rename]
    rfl
  rw [h, RingHom.comp_apply]

/-- Common factors at two neighboring sites of the identity product. -/
private noncomputable def commonFactors {m : ℕ} (i : Fin m) (c : Fin (m + 1)) :
    SitePoly (m + 1) :=
  (∏ p ∈ Finset.range i.val, (1 + C (xVar (p + 1)) * X c)) *
    ∏ k ∈ Finset.range (m - (i.val + 1)), (1 - C (uVar (k + 1)) * X c)

/-- At a site `c` of the identity, the two ranges count the smaller and larger labels. -/
private noncomputable def factorsAt {m : ℕ} (c : Fin (m + 1)) : SitePoly (m + 1) :=
  (∏ p ∈ Finset.range c.val, (1 + C (xVar (p + 1)) * X c)) *
    ∏ k ∈ Finset.range (m - c.val), (1 - C (uVar (k + 1)) * X c)

/-- The identity denominator times its relabeled site product satisfies the ascent equation. -/
private theorem initial_rename_swap {m : ℕ} (i : Fin m) :
    let s := Equiv.swap i.castSucc i.succ
    let D := bondDenominator (Equiv.refl (Fin (m + 1))) i.castSucc
    D * rename s (initialSiteFactors (m + 1)) = rename s D * initialSiteFactors (m + 1) := by
  dsimp only
  let a := i.castSucc
  let b := i.succ
  let s := Equiv.swap a b
  let D := bondDenominator (Equiv.refl (Fin (m + 1))) a
  let rest := ((Finset.univ : Finset (Fin (m + 1))).erase a).erase b
  let restProduct := ∏ c ∈ rest, factorsAt c
  have hb : nextSite a = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  have hab : a < b := Nat.lt_succ_self _
  have hl : m - i.val = m - (i.val + 1) + 1 := by omega
  have hv : (m + 1) + 1 - (b.val + 1) = m - (i.val + 1) + 1 := by
    simp only [b, Fin.val_succ]
    omega
  have hD : D = (1 - C (uVar (m - (i.val + 1) + 1)) * X a) *
      (1 + C (xVar (i.val + 1)) * X b) := by
    simp only [D, bondDenominator, hb, Equiv.refl_apply, min_eq_left hab.le,
      max_eq_right hab.le, vVar, hv, a, Fin.val_castSucc]
  have ha : factorsAt a = commonFactors i a * (1 - C (uVar (m - (i.val + 1) + 1)) * X a) := by
    simp only [factorsAt, a, Fin.val_castSucc, hl, Finset.prod_range_succ, commonFactors, mul_assoc]
  have hb' : factorsAt b = commonFactors i b * (1 + C (xVar (i.val + 1)) * X b) := by
    simp only [factorsAt, b, Fin.val_succ, Finset.prod_range_succ, commonFactors]
    ring
  have hP : initialSiteFactors (m + 1) =
      restProduct * (commonFactors i a * commonFactors i b) * D := by
    change (∏ c, factorsAt c) = _
    have hm : b ∈ (Finset.univ : Finset (Fin (m + 1))).erase a :=
      Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ _⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ← Finset.prod_erase_mul _ _ hm]
    rw [ha, hb', hD]
    change restProduct * _ * _ = _
    ring
  have hr : rename s restProduct = restProduct := by
    simp only [restProduct, map_prod]
    apply Finset.prod_congr rfl
    intro c hc
    have hcb := (Finset.mem_erase.mp hc).1
    have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    simp only [s, factorsAt, map_mul, map_prod, map_add, map_one, map_sub, rename_C, rename_X,
      Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hc (c : Fin (m + 1)) : rename s (commonFactors i c) = commonFactors i (s c) := by
    simp only [commonFactors, map_mul, map_prod, map_add, map_one, map_sub, rename_C, rename_X]
  change D * rename s (initialSiteFactors _) = rename s D * initialSiteFactors _
  rw [hP, map_mul, map_mul, map_mul, hr, hc, hc]
  simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- The vector exchange equations without a prescribed scalar. -/
def RationalExchange (F : Equiv.Perm (Fin n) → SiteFraction n) : Prop :=
  ∀ w i, ι (bondDenominator w i) * (F w - fractionRename (Equiv.swap i (nextSite i)) (F w)) =
    ι (X i - X (nextSite i)) *
      (ι (C (incomingRate w i)) * F (swapAdjacent w i) - ι (C (outgoingRate w i)) * F w)

/-- A polynomial with constant site coefficient one is nonzero in the fraction field. -/
private theorem fraction_ne_zero_of_constant (p : SitePoly n)
    (hp : constantCoeff p = 1) : ι p ≠ 0 := by
  intro hz
  have h := (IsFractionRing.injective (SitePoly n) (SiteFraction n)) (hz.trans (map_zero ι).symm)
  rw [h, map_zero] at hp
  exact zero_ne_one hp

/-- Normalizing a rational solution with nonzero identity entry constructs an integral
stationary family and its spectral extension. -/
theorem steady_and_spectral_of_rational (hn : 3 ≤ n)
    (F : Equiv.Perm (Fin n) → SiteFraction n) (hF : RationalExchange F)
    (hr : ∀ w, F ((finRotate n).symm.trans w) = fractionRename (finRotate n) (F w))
    (he : F (Equiv.refl _) ≠ 0) :
    ∃ ψ G, IsSteadyState (n := n) ψ ∧ IsSpectralFamily ψ G := by
  cases n with
  | zero => omega
  | succ m =>
    let e := Equiv.refl (Fin (m + 1))
    let p := initialSiteFactors (m + 1)
    let c := algebraMap (SitePoly (m + 1)) (SiteFraction (m + 1))
    let r := c (C (identityWeight (m + 1)) * p) / F e
    let H := fun w => r * F w
    have hs (s : Equiv.Perm (Fin (m + 1))) : fractionRename s r = r := by
      let P : Submonoid (Equiv.Perm (Fin (m + 1))) :=
        { carrier := {s | fractionRename s r = r}
          one_mem' := fractionRename_refl r
          mul_mem' := fun {s t} hs ht => by
            exact (fractionRename_mul s t r).trans
              (by rw [show fractionRename t r = r from ht]; exact hs) }
      have hP : Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) ≤
          P := by
        apply Submonoid.closure_le.mpr
        rintro _ ⟨i, rfl⟩
        let a := i.castSucc
        let b := i.succ
        let D := bondDenominator e a
        let t := Equiv.swap a b
        have hb : nextSite a = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
        have hab : a < b := Nat.lt_succ_self _
        have hout : outgoingRate e a = xVar (i.val + 1) + vVar (m + 1) (b.val + 1) := by
          simp only [outgoingRate, hb, e, Equiv.refl_apply, hab, ite_true, particleRate,
            jumpRate, vVar, a, Fin.val_castSucc]
        have hin : incomingRate e a = 0 := by
          simp only [incomingRate, outgoingRate, swapAdjacent, hb, Equiv.trans_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right, e, Equiv.refl_apply,
            hab.not_gt, ite_false]
        have hD : D + (X a - X b) * C (outgoingRate e a) = rename t D := by
          simp only [D, bondDenominator, hb, e, Equiv.refl_apply, min_eq_left hab.le,
            max_eq_right hab.le, t, hout, map_mul, map_sub, map_add, map_one, rename_C, rename_X,
            Equiv.swap_apply_left, Equiv.swap_apply_right, a, Fin.val_castSucc]
          ring
        have h := hF e a
        simp only [hb, hin, map_zero, zero_mul, zero_sub] at h
        change c D * (F e - fractionRename t (F e)) =
          c (X a - X b) * -(c (C (outgoingRate e a)) * F e) at h
        have hF' : c D * fractionRename t (F e) = c (rename t D) * F e := by
          rw [← hD, map_add, map_mul]
          linear_combination -h
        have hp' : c D * c (rename t p) = c (rename t D) * c p := by
          simpa only [map_mul] using congrArg c (initial_rename_swap i)
        have ht : fractionRename t (F e) ≠ 0 := by
          intro hz
          apply he
          have hh := fractionRename_mul t t (F e)
          rw [show t * t = 1 from Equiv.swap_mul_self _ _, hz, map_zero] at hh
          exact (fractionRename_refl _).symm.trans hh
        have hd : c D ≠ 0 := fraction_ne_zero_of_constant _ (by simp [D, bondDenominator])
        change fractionRename t r = r
        simp only [r, map_div₀]
        have hc (g : SitePoly (m + 1)) : fractionRename t (c g) = c (rename t g) :=
          fractionRename_algebraMap _ _
        simp only [hc, map_mul, rename_C]
        apply (div_eq_div_iff ht he).mpr
        have hcommon : c (rename t p) * F e = c p * fractionRename t (F e) := by
          apply mul_left_cancel₀ hd
          calc
            _ = (c D * c (rename t p)) * F e := by ring
            _ = (c (rename t D) * F e) * c p := by rw [hp']; ring
            _ = _ := by rw [← hF']; ring
        rw [← show e = Equiv.refl (Fin (m + 1)) from rfl, mul_assoc, mul_assoc, hcommon]
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hP
      exact hP (Submonoid.mem_top s)
    have hb : H e = c (C (identityWeight (m + 1)) * p) := div_mul_cancel₀ _ he
    have hrot (w : Equiv.Perm (Fin (m + 1))) :
        H ((finRotate (m + 1)).symm.trans w) = fractionRename (finRotate (m + 1)) (H w) := by
      simp only [H, hr, map_mul, hs]
    have hex : RationalExchange H := by
      intro w i
      simp only [H, map_mul, hs, ← mul_sub]
      linear_combination r * hF w i
    obtain ⟨ψ, G, hψ, hG, _, _⟩ := exists_steady_and_spectral_of_rational_exchange hn c
      (IsFractionRing.injective _ _) fractionRename fractionRename_algebraMap H hb hrot hex
    exact ⟨ψ, G, hψ, hG⟩

/-- A rational solution with nonzero identity entry can be normalized to the initial product.
The scalar is invariant under every adjacent swap, hence under all site permutations. -/
@[tasep_schubert "lem_exchange_rational_normalization"]
theorem normalize_rational_exchange (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (F : Equiv.Perm (Fin n) → SiteFraction n) (hF : RationalExchange F)
    (hr : ∀ w, F ((finRotate n).symm.trans w) = fractionRename (finRotate n) (F w))
    (he : F (Equiv.refl _) ≠ 0) : ∃ G, IsSpectralFamily ψ G := by
  obtain ⟨φ, G, hφ, hG⟩ := steady_and_spectral_of_rational hn F hF hr he
  exact ⟨G, hφ.unique hψ ▸ hG⟩

end TasepSchubert.Exchange
