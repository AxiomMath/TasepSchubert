/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.SpliceLengths
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Order
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Rotating geometric rows

A rotated incomplete row becomes an extended row times the missing site's linear factor.
-/

public section

namespace TasepSchubert.SpectralProof

open Finset

/-- The set of sites in a row of length `L`. -/
private def rowSites (n L : ℕ) : Finset (Fin n) := univ.filter fun c => c.val < L

/-- The geometric row supported on an arbitrary set of sites. -/
private def geometricRow {A : Type*} [CommSemiring A] {n : ℕ}
    (s : Finset (Fin n)) (z : A) : MvPowerSeries (Fin n) A :=
  fun d => if d.support ⊆ s then z ^ d.sum (fun _ e => e) else 0

/-- The linear factor that cancels the geometric series at site `c`. -/
private noncomputable def rowNumerator {A : Type*} [CommRing A] {n : ℕ}
    (c : Fin n) (z : A) : MvPowerSeries (Fin n) A :=
  1 - MvPowerSeries.C z * MvPowerSeries.X c

/-- Renaming takes the support condition of a geometric row to the image of its sites. -/
private theorem rename_geometricRow {A : Type*} [CommSemiring A] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (z : A) :
    MvPowerSeries.rename e (geometricRow s z) = geometricRow (s.map e.toEmbedding) z := by
  ext d
  have hd : d ∈ Set.range (Finsupp.embDomain e.toEmbedding) := by
    rw [Finsupp.mem_range_embDomain_iff]
    exact fun x _ => e.surjective x
  obtain ⟨d, rfl⟩ := hd
  change MvPowerSeries.coeff _ (MvPowerSeries.rename e.toEmbedding (geometricRow s z)) = _
  rw [MvPowerSeries.coeff_embDomain_rename]
  change (if d.support ⊆ s then z ^ d.sum (fun _ a => a) else 0) =
    if (Finsupp.embDomain e.toEmbedding d).support ⊆ s.map e.toEmbedding then
      z ^ (Finsupp.embDomain e.toEmbedding d).sum (fun _ a => a) else 0
  simp only [Finsupp.support_embDomain, Finsupp.sum_embDomain, Finset.map_subset_map]

/-- Cancelling a site leaves the row on the remaining sites. -/
private theorem erase_geometricRow {A : Type*} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (c : Fin n) (z : A) (hc : c ∈ s) :
    rowNumerator c z * geometricRow s z = geometricRow (s.erase c) z := by
  classical
  ext d
  rw [rowNumerator, sub_mul, one_mul, map_sub, mul_assoc, MvPowerSeries.coeff_C_mul]
  change _ - z * MvPowerSeries.coeff d
    (MvPowerSeries.monomial (Finsupp.single c 1) 1 * geometricRow s z) = _
  rw [MvPowerSeries.coeff_monomial_mul]
  change (if d.support ⊆ s then z ^ d.sum (fun _ a => a) else 0) -
    z * (if Finsupp.single c 1 ≤ d then
      1 * (if (d - Finsupp.single c 1).support ⊆ s then
        z ^ (d - Finsupp.single c 1).sum (fun _ a => a) else 0) else 0) =
    if d.support ⊆ s.erase c then z ^ d.sum (fun _ a => a) else 0
  by_cases h : Finsupp.single c 1 ≤ d
  · let e := d - Finsupp.single c 1
    have he : Finsupp.single c 1 + e = d := add_tsub_cancel_of_le h
    have hs : d.support = insert c e.support := by
      rw [← he, Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero,
        singleton_union]
    have hsum : d.sum (fun _ a => a) = e.sum (fun _ a => a) + 1 := by
      rw [← he, Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp),
        add_comm]
    simp [h, hs, hsum, e, insert_subset_iff, hc, pow_succ', mul_ite]
  · have hz : c ∉ d.support := by
      simpa [Finsupp.single_le_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero] using h
    simp [h, subset_erase, hz]

/-- The full set of sites is fixed by every permutation. -/
private theorem map_rowSites_full {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (rowSites n n).map e.toEmbedding = rowSites n n := by
  simp [rowSites]

/-- Rotating a proper prefix adds one to each site index, leaving out site zero. -/
private theorem map_rowSites_rotate {n L : ℕ} (c : Fin n) (hc : c.val = 0) (hL : L < n) :
    (rowSites n L).map (finRotate n).toEmbedding = (rowSites n (L + 1)).erase c := by
  cases n with
  | zero => exact Fin.elim0 c
  | succ n =>
    ext x
    obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective x
    rw [mem_map_equiv, Equiv.symm_apply_apply, mem_erase]
    simp only [rowSites, mem_filter, mem_univ, true_and]
    rw [Fin.ne_iff_vne, hc, coe_finRotate]
    by_cases hlast : i = Fin.last n
    · subst i
      simp [show ¬ n < L by omega]
    · simp only [ite_eq_right hlast]
      omega

/-- Rotating a short row releases the zero-site numerator; a full row stays unchanged. -/
private theorem rename_row_rotate {A : Type*} [CommRing A] {n L : ℕ}
    (c : Fin n) (hc : c.val = 0) (hL : L ≤ n) (z : A) :
    MvPowerSeries.rename (finRotate n) (H L z) =
      H (min n (L + 1)) z * (if L < n then rowNumerator c z else 1) := by
  change MvPowerSeries.rename (finRotate n) (geometricRow (rowSites n L) z) =
    geometricRow (rowSites n (min n (L + 1))) z * _
  rw [rename_geometricRow]
  by_cases h : L < n
  · rw [ite_eq_left h, min_eq_right (by omega), map_rowSites_rotate c hc h, mul_comm,
      erase_geometricRow _ _ _ (by simp [rowSites, hc])]
  · obtain rfl : L = n := by omega
    rw [ite_eq_right h, min_eq_left (by omega), mul_one, map_rowSites_full]

/-- A row containing both swapped sites is fixed by the swap. -/
private theorem rename_row_swap {A : Type*} [CommSemiring A] {n L : ℕ}
    (i j : Fin n) (hi : i.val < L) (hj : j.val < L) (z : A) :
    MvPowerSeries.rename (Equiv.swap i j) (H L z) = H L z := by
  change MvPowerSeries.rename (Equiv.swap i j) (geometricRow (rowSites n L) z) = _
  rw [rename_geometricRow]
  congr 1
  ext c
  rw [mem_map_equiv, Equiv.symm_swap]
  simp only [rowSites, mem_filter, mem_univ, true_and, Equiv.swap_apply_def]
  split_ifs with h h'
  · simp [h, hi, hj]
  · simp [h', hi, hj]
  · rfl

/-- Substituting a site into `sprouts` gives the product of the released linear factors. -/
private theorem eval_sprouts {m n : ℕ} (t : Fin m → ℕ) (c : Fin n) :
    ((sprouts n t).eval₂ MvPolynomial.C (MvPolynomial.X c) :
      MvPolynomial (Fin n) (MovePolynomial m)) =
      (∏ i ∈ active n t, (1 - MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X c)) := by
  change Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X c) (sprouts n t) = _
  simp only [sprouts, map_prod, map_sub, map_one, map_mul, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]

/-- Rotating the old integrand releases the active factors and leaves a symmetric core. -/
@[tasep_schubert "lem_coeff_rotate"]
theorem rotateIntegrand {m n : ℕ} (t : Fin m → ℕ) (r : Fin n) (hr : 0 < r.val)
    (ht : ∀ i, r.val ≤ t i ∧ t i < n) :
    MvPowerSeries.rename (finRotate n) (spectralIntegrand n t) = carry n t *
      ((sprouts n t).eval₂ MvPolynomial.C (MvPolynomial.X (⟨0, by omega⟩ : Fin n)) :
        MvPolynomial (Fin n) (MovePolynomial m)) ∧
    ∀ (i j : Fin n), j.val = i.val + 1 → j ≤ r →
      MvPowerSeries.rename (Equiv.swap i j) (carry n t) = carry n t := by
  classical
  let a := ExtractionData.ofTypes n t
  let c : Fin n := ⟨0, by omega⟩
  have ha : ∀ i, i ∈ active n t ↔ a.L i < n := (spliceLengths t r hr ht).2.1
  constructor
  · change MvPowerSeries.rename (finRotate n)
      (MvPowerSeries.C (D a.b * B n a.b) * ∏ i, H (a.L i) (MvPolynomial.X i)) =
      (MvPowerSeries.C (D a.b * B n a.b) *
        ∏ i, H (min n (a.L i + 1)) (MvPolynomial.X i)) *
        (↑((sprouts n t).eval₂ MvPolynomial.C (MvPolynomial.X c) :
          MvPolynomial (Fin n) (MovePolynomial m)) : MvPowerSeries (Fin n) (MovePolynomial m))
    simp only [map_mul, MvPowerSeries.rename_C, map_prod]
    have hrow (i : Fin m) : MvPowerSeries.rename (finRotate n)
        (H (a.L i) (MvPolynomial.X (R := WeightPoly) i)) =
        H (min n (a.L i + 1)) (MvPolynomial.X i) *
          (if i ∈ active n t then rowNumerator c (MvPolynomial.X i) else 1) := by
      simpa only [ha] using
        rename_row_rotate (L := a.L i) c rfl (Nat.min_le_left n _) (MvPolynomial.X i)
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, ← mul_assoc, eval_sprouts]
    congr 1
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom (∏ i ∈ active n t, _)
    rw [← Finset.prod_filter (fun i => i ∈ active n t)]
    simp only [filter_mem_eq_inter, univ_inter, map_prod, map_sub, map_one, map_mul,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
      rowNumerator]
  · intro i j hij hjr
    simp only [carry, map_mul, map_prod, MvPowerSeries.rename_C]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    change MvPowerSeries.rename (Equiv.swap i j) (H (min n (a.L k + 1)) (MvPolynomial.X k)) = _
    have hl : r.val < min n (a.L k + 1) := by
      have hrn := r.isLt
      obtain ⟨hkt, hkn⟩ := ht k
      dsimp only [a, ExtractionData.L, ExtractionData.r, ExtractionData.ofTypes]
      omega
    have hjr' : j.val ≤ r.val := hjr
    exact rename_row_swap i j (by omega) (by omega) _

end TasepSchubert.SpectralProof
