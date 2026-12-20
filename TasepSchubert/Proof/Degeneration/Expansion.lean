/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Expansions
import TasepSchubert.Defs.Schubert
import TasepSchubert.Defs.Spectral
import TasepSchubert.Definitions
import TasepSchubert.Proof.Encoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Defs

/-!
# Polynomial operations on the degeneration expansions

Multiplication by the canonical rate product augments the rate factors term by term.
A simultaneous rotation renames the site factors but preserves the Schubert indices.
-/

public section

namespace TasepSchubert

open MvPolynomial
open scoped BigOperators

/-- Every factor in `η` is an allowed rate. Collecting repeated factors gives its exponent
vector on the staircase of allowed pairs. -/
private theorem eta_eq_rateProduct {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∃ e, eta w = schubertRateProduct n e := by
  let rate (a : ↥(schubertRatePairs n)) := jumpRate a.val.1 a.val.2
  apply (Submonoid.mem_closure_range_iff_of_fintype (f := rate)).mp
  unfold eta
  refine Submonoid.prod_mem _ fun r _ ↦ Submonoid.prod_mem _ fun h hh ↦
    Submonoid.prod_mem _ fun p hp ↦ Submonoid.subset_closure ?_
  obtain ⟨hrh, hhn⟩ := mem_cSet_bounds w hh
  obtain ⟨hp₁, hpr⟩ := Finset.mem_Icc.mp hp
  have ha : (p, n + 1 - h) ∈ schubertRatePairs n := mem_schubertRatePairs.mpr
    ⟨by omega, by omega, by omega⟩
  exact ⟨⟨(p, n + 1 - h), ha⟩, rfl⟩

/-- Multiplying a double Schubert rate expansion by `η` preserves the Schubert indices and
adds rate multiplicities in each term (Theorem 2.1(ii)). -/
theorem DoubleSchubertRatePositive.mul_eta {n : ℕ} {allowIdentity : Prop} {f : WeightPoly}
    (hf : DoubleSchubertRatePositive n allowIdentity f) (w : Equiv.Perm (Fin n)) :
    DoubleSchubertRatePositive n allowIdentity (eta w * f) := by
  obtain ⟨e, he⟩ := eta_eq_rateProduct w
  obtain ⟨N₀, hN₀⟩ := hf
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨m, terms, c, hc⟩ := hN₀ N hN
  refine ⟨m, fun j ↦ ((terms j).1, e + (terms j).2), c, ?_⟩
  simp only [hc, Finset.mul_sum, nsmul_eq_mul, he, schubertRateProduct, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- The constant lift of a staircase rate product is an allowed product of site forms. -/
private theorem C_rateProduct_mem {n : ℕ} (e : ↥(schubertRatePairs n) → ℕ) :
    C (schubertRateProduct n e) ∈ Submonoid.closure (SiteForms n) := by
  simp only [schubertRateProduct, map_prod, map_pow]
  refine Submonoid.prod_mem _ fun a _ ↦ pow_mem (Submonoid.subset_closure ?_) _
  exact Or.inl ⟨a.val, a.property, rfl⟩

/-- Multiplying a site expansion by `η` appends only permitted constant rate factors
(Theorem 6.2). -/
theorem HasSiteExpansion.mul_eta {n : ℕ} {w : Equiv.Perm (Fin n)} {f : SitePoly n}
    (hf : HasSiteExpansion w f) : HasSiteExpansion w (C (eta w) * f) := by
  obtain ⟨e, he⟩ := eta_eq_rateProduct w
  have hη : C (eta w) ∈ Submonoid.closure (SiteForms n) := by
    rw [he]
    exact C_rateProduct_mem e
  obtain ⟨N₀, hN₀⟩ := hf
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨m, terms, c, hc⟩ := hN₀ N hN
  refine ⟨m, fun j ↦ ((terms j).1, ⟨C (eta w) * (terms j).2.val,
    mul_mem hη (terms j).2.property⟩), c, ?_⟩
  simp only [hc, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- Renaming site variables carries permitted factors to permitted factors and hence preserves
membership in the monoid they generate. -/
private theorem rename_mem_siteForms_closure {n : ℕ} (r : Fin n → Fin n) {f : SitePoly n}
    (hf : f ∈ Submonoid.closure (SiteForms n)) :
    rename r f ∈ Submonoid.closure (SiteForms n) := by
  let S := Submonoid.closure (SiteForms n)
  change f ∈ S.comap (rename r : SitePoly n →ₐ[WeightPoly] SitePoly n).toRingHom.toMonoidHom
  refine Submonoid.closure_le.mpr (fun g hg ↦ ?_) hf
  change rename r g ∈ S
  apply Submonoid.subset_closure
  rcases hg with ⟨a, ha, rfl⟩ | ⟨p, i, hp, hpn, rfl⟩ | ⟨k, i, hk, hkn, rfl⟩
  · exact Or.inl ⟨a, ha, rename_C r _⟩
  · exact Or.inr (Or.inl ⟨p, r i, hp, hpn, by rw [map_add, rename_C, rename_X]⟩)
  · exact Or.inr (Or.inr ⟨k, r i, hk, hkn, by rw [map_sub, rename_C, rename_X]⟩)

/-- A site expansion is transported by renaming the site variables. The Schubert indices stay
unchanged, so an allowed identity term must remain allowed for the target word. -/
theorem HasSiteExpansion.rename {n : ℕ} {w v : Equiv.Perm (Fin n)} {f : SitePoly n}
    (hf : HasSiteExpansion w f) (r : Fin n → Fin n)
    (hwv : IsRotatedIdentity w → IsRotatedIdentity v) :
    HasSiteExpansion v (MvPolynomial.rename r f) := by
  obtain ⟨N₀, hN₀⟩ := hf
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨m, terms, c, hc⟩ := hN₀ N hN
  refine ⟨m, fun j ↦ (⟨(terms j).1.val, (terms j).1.property.1,
    (terms j).1.property.2.imp_left hwv⟩,
    ⟨MvPolynomial.rename r (terms j).2.val,
      rename_mem_siteForms_closure r (terms j).2.property⟩),
    c, ?_⟩
  simp only [hc, map_sum, map_nsmul, map_mul, rename_C]

/-- Reversing all site exponents commutes with any permutation of sites. -/
private theorem reverseSites_rename {n : ℕ} (r : Equiv.Perm (Fin n)) (f : SitePoly n) :
    reverseSites (rename r f) = rename r (reverseSites f) := by
  classical
  rw [reverseSites, support_rename_of_injective r.injective,
    Finset.sum_image (Finsupp.mapDomain_injective r.injective).injOn, reverseSites, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_rename_mapDomain _ r.injective, map_mul, rename_C, map_prod]
  simp only [map_pow, rename_X, Finsupp.mapDomain_equiv_apply]
  congr 1
  exact (Fintype.prod_equiv r (fun i ↦ (X (r i) : SitePoly n) ^ (n - 1 - e i))
    (fun i ↦ X i ^ (n - 1 - e (r.symm i))) (fun i ↦ by rw [Equiv.symm_apply_apply])).symm

/-- Advancing the three sites in a cyclic-order test by one preserves the test. -/
private theorem rotate_cyclicBetween {n : ℕ} (a b c : Fin n) :
    cyclicBetween (finRotate n a) (finRotate n b) (finRotate n c) ↔ cyclicBetween a b c := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hlast (i : Fin (n + 1)) : i = Fin.last n ↔ i.val = n :=
      ⟨congrArg Fin.val, fun h => Fin.ext h⟩
    simp only [cyclicBetween, Fin.lt_def, coe_finRotate, hlast]
    repeat' first | omega | split

/-- Reading the word one site earlier does not affect the cyclic sets defining `η`. -/
private theorem cSet_rotate {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) :
    cSet ((finRotate n).symm.trans w) r = cSet w r := by
  by_cases hr : 0 < r ∧ r < n
  · simp only [cSet, dite_eq_left hr, Equiv.symm_trans_apply, Equiv.symm_symm]
    congr 1
    apply Finset.filter_congr
    intro h _
    exact and_congr_right fun _ ↦ rotate_cyclicBetween _ _ _
  · simp [cSet, hr]

/-- The canonical rate product is invariant under right rotation. -/
private theorem eta_rotate {n : ℕ} (w : Equiv.Perm (Fin n)) :
    eta ((finRotate n).symm.trans w) = eta w := by
  simp only [eta, cSet_rotate]

/-- The canonical rate product is invariant under reading the word `k` sites later. -/
private theorem eta_rotate_pow {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    eta (w * finRotate n ^ k) = eta w := by
  induction k with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    have h := eta_rotate (w * finRotate n ^ k * finRotate n)
    change eta (w * finRotate n ^ k * finRotate n * (finRotate n)⁻¹) = _ at h
    rw [mul_inv_cancel_right] at h
    rw [pow_succ, ← mul_assoc, ← h, ih]

/-- Renaming the sites by `k` right shifts recovers the spectral weight before shifting the
word `k` sites to the left. -/
theorem spectral_rotate_pow {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    {G : Equiv.Perm (Fin n) → SitePoly n} (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (k : ℕ) :
    G w = rename (finRotate n ^ k) (G (w * finRotate n ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one]
    exact (rename_id_apply _).symm
  | succ k ih =>
    have h := hG.rotate (w * finRotate n ^ k * finRotate n)
    change G (w * finRotate n ^ k * finRotate n * (finRotate n)⁻¹) = _ at h
    rw [mul_inv_cancel_right] at h
    rw [ih, h, rename_rename, pow_succ, ← mul_assoc, Equiv.Perm.coe_mul]

/-- The homogenized spectral weight and its reduced expansion rotate together. This is the
polynomial transport from a rotated word back to the original word. -/
theorem IsSpectralFamily.transport_siteExpansion {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    {G : Equiv.Perm (Fin n) → SitePoly n} (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (k : ℕ) (F : SitePoly n)
    (hF : reverseSites (G ((finRotate n ^ k).trans w)) =
      C (eta ((finRotate n ^ k).trans w)) * F)
    (hpos : HasSiteExpansion ((finRotate n ^ k).trans w) F) :
    ∃ Q : SitePoly n, reverseSites (G w) = C (eta w) * Q ∧
      HasSiteExpansion w (reverseSites (G w)) ∧ HasSiteExpansion w Q := by
  let r : Equiv.Perm (Fin n) := finRotate n ^ k
  have he : reverseSites (G w) = C (eta w) * rename r F := by
    rw [spectral_rotate_pow hG w k, reverseSites_rename]
    change rename r (reverseSites (G (r.trans w))) = _
    rw [hF, map_mul, rename_C]
    exact congrArg (fun p ↦ C p * rename r F) (eta_rotate_pow w k)
  have hQ : HasSiteExpansion w (rename r F) := hpos.rename r (by
    rintro ⟨l, hl⟩
    let R := finRotate n
    change w * R ^ k = R ^ l at hl
    have hv : w * R ^ k ∈ Subgroup.zpowers R := by
      rw [hl]
      exact Subgroup.npow_mem_zpowers R l
    have hw := (Subgroup.zpowers R).mul_mem hv
      ((Subgroup.zpowers R).inv_mem (Subgroup.npow_mem_zpowers R k))
    rw [mul_inv_cancel_right] at hw
    obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff w R).mp
      ((isOfFinOrder_of_finite R).mem_powers_iff_mem_zpowers.mpr hw)
    exact ⟨j, hj.symm⟩)
  exact ⟨rename r F, he, he.symm ▸ hQ.mul_eta, hQ⟩

/-- To establish both site expansions in Theorem 6.2, it suffices to construct a reduced
expansion for every word that starts with label `1`. -/
theorem IsSpectralFamily.siteExpansions_of_startsWithOne {n : ℕ} (hn : 3 ≤ n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} {G : Equiv.Perm (Fin n) → SitePoly n}
    (hG : IsSpectralFamily ψ G)
    (hfirst : ∀ v : Equiv.Perm (Fin n), v ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      ∃ F : SitePoly n, reverseSites (G v) = C (eta v) * F ∧ HasSiteExpansion v F)
    (w : Equiv.Perm (Fin n)) :
    ∃ F : SitePoly n, reverseSites (G w) = C (eta w) * F ∧
      HasSiteExpansion w (reverseSites (G w)) ∧ HasSiteExpansion w F := by
  let : NeZero n := ⟨by omega⟩
  let i := w.symm 0
  let v := (finRotate n ^ i.val).trans w
  have hi : (finRotate n ^ i.val) (0 : Fin n) = i := by
    rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate (k := i), finCycle_apply, zero_add]
  have hv : v ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have hz : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [← hz]
    exact (congrArg w hi).trans (w.apply_symm_apply 0)
  obtain ⟨F, hF, hpos⟩ := hfirst v hv
  exact hG.transport_siteExpansion w i.val F hF hpos

end TasepSchubert
