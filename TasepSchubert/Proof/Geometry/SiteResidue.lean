/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
public import TasepSchubert.Defs.FlagInputs
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Defs.Slices
public import TasepSchubert.Proof.Tower.Segre
public import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.MvPowerSeries.Rename
import TasepSchubert.Proof.Birational.Canonical
import TasepSchubert.Proof.Chow.CommutingEvaluation
import TasepSchubert.Proof.Geometry.IncidencePush
import TasepSchubert.Proof.Maximality
import TasepSchubert.Proof.Tower.Residue
import TasepSchubert.Proof.Specialization
import TasepSchubert.Proof.SpectralFormula

/-!
# The site coefficient transported through the incidence tower

Reorder the geometric factors of the spectral formula by site. At site `c` the
reaching move columns form the prefix of length `q c`, so their geometric factors
are the complete series reciprocal to the Chern series of `W_(q c)`.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open Finset Tower

private theorem coeff_toMvPowerSeries_site {R : Type*} [CommSemiring R]
    {n : ℕ} (c : Fin n) (f : PowerSeries R) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (PowerSeries.toMvPowerSeries c f) =
      if d = Finsupp.single c (d c) then PowerSeries.coeff (d c) f else 0 := by
  let e : Unit ↪ Fin n := ⟨fun _ => c, fun _ _ _ => Subsingleton.elim _ _⟩
  rw [PowerSeries.toMvPowerSeries_apply]
  change MvPowerSeries.coeff d (MvPowerSeries.rename e f) = _
  by_cases h : d = Finsupp.single c (d c)
  · rw [ite_eq_left h]
    have he : Finsupp.embDomain e (Finsupp.single () (d c)) = Finsupp.single c (d c) := by
      rw [Finsupp.embDomain_single]
      rfl
    calc
      _ = MvPowerSeries.coeff (Finsupp.embDomain e (Finsupp.single () (d c)))
          (MvPowerSeries.rename e f) := congrArg (MvPowerSeries.coeff · _) (h.trans he.symm)
      _ = _ := by rw [MvPowerSeries.coeff_embDomain_rename, PowerSeries.coeff_coeToMvPowerSeries]
  · rw [ite_eq_right h]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨x, rfl⟩
    have hx : x = Finsupp.single () (x ()) := by ext; simp
    have he : x.mapDomain e = Finsupp.single c (x ()) := by
      conv_lhs => rw [hx, Finsupp.mapDomain_single]
      rfl
    apply h
    rw [he, Finsupp.single_eq_same]

/-- Independent univariate factors contribute independently to a site monomial coefficient. -/
theorem coeff_prod_siteSeries {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → PowerSeries R) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (∏ c, PowerSeries.toMvPowerSeries c (f c)) =
      ∏ c, PowerSeries.coeff (d c) (f c) := by
  let e : Fin n →₀ (Fin n →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm (fun c => Finsupp.single c (d c))
  have he (c : Fin n) : e c = Finsupp.single c (d c) := rfl
  have he' : e ∈ finsuppAntidiag univ d := by
    rw [mem_finsuppAntidiag]
    exact ⟨by simp only [he, Finsupp.univ_sum_single], subset_univ _⟩
  rw [MvPowerSeries.coeff_prod, sum_eq_single e]
  · simp only [he, coeff_toMvPowerSeries_site, Finsupp.single_eq_same, ite_true]
  · intro g hg hne
    have hbad : ∃ c, g c ≠ Finsupp.single c (g c c) := by
      by_contra! hgood
      have hs := (mem_finsuppAntidiag.mp hg).1
      apply hne
      apply Finsupp.ext
      intro c
      rw [he, hgood c]
      apply congrArg (Finsupp.single c)
      have hsum := congrArg (fun d : Fin n →₀ ℕ => d c) hs
      rw [Finsupp.finsetSum_apply] at hsum
      rw [← hsum]
      symm
      refine sum_eq_single c (fun j _ hj => ?_) (fun h => (h (mem_univ c)).elim)
      rw [hgood j, Finsupp.single_eq_of_ne hj.symm]
    obtain ⟨c, hc⟩ := hbad
    exact prod_eq_zero (mem_univ c) (by rw [coeff_toMvPowerSeries_site, ite_eq_right hc])
  · intro h
    exact (h he').elim

private theorem H_eq_prod_geometric {R : Type*} [CommSemiring R] {n : ℕ}
    (L : ℕ) (z : R) : H (n := n) L z = ∏ c, PowerSeries.toMvPowerSeries c
      (if c.val < L then PowerSeries.mk (z ^ ·) else 1) := by
  classical
  ext1 d
  rw [coeff_prod_siteSeries, coeff_H]
  by_cases hd : d.support ⊆ univ.filter (fun c : Fin n => c.val < L)
  · rw [ite_eq_left hd]
    calc
      _ = ∏ c : Fin n, z ^ d c := by
        rw [← Finsupp.prod_pow, Finsupp.prod, prod_pow_eq_pow_sum]
        rfl
      _ = _ := by
        refine prod_congr rfl fun c _ => ?_
        by_cases hc : c.val < L
        · simp [hc]
        · have hz : d c = 0 := by
            by_contra! hn
            exact hc (mem_filter.mp (hd (Finsupp.mem_support_iff.mpr hn))).2
          simp [hc, hz]
  · rw [ite_eq_right hd]
    symm
    have hbad : ∃ c ∈ d.support, ¬ c.val < L := by
      by_contra! h
      exact hd fun c hc => mem_filter.mpr ⟨mem_univ _, h c hc⟩
    obtain ⟨c, hc, hL⟩ := hbad
    exact prod_eq_zero (mem_univ c) (by simp [hL, Finsupp.mem_support_iff.mp hc])

/-- The number of columns reaching a site is bounded by the length of the move list. -/
theorem site_q_le {n m : ℕ} (a : ExtractionData n m) (c : Fin n) : a.q c ≤ m :=
  (card_filter_le _ _).trans_eq (card_fin _)

/-- Each particle cutoff is a step of the rank-`n - 1` first flag. -/
theorem site_p_le_rows {n m : ℕ} (a : ExtractionData n m) (c : Fin n) : a.p c ≤ n - 1 := by
  have := site_q_le a c
  have := c.isLt
  unfold ExtractionData.p
  omega

private theorem site_length_antitone {n m : ℕ} (a : ExtractionData n m) (ha : Monotone a.b) :
    Antitone a.L := by
  intro i j hij
  have hb := ha hij
  have hv : i.val ≤ j.val := hij
  unfold ExtractionData.L ExtractionData.r
  apply min_le_min_left
  omega

private theorem site_reaching_eq_prefix {n m : ℕ} (a : ExtractionData n m)
    (ha : Monotone a.b) (c : Fin n) :
    (univ.filter fun j : Fin m => c.val < a.L j) =
      univ.map (Fin.castLEEmb (site_q_le a c)) := by
  let S := univ.filter fun j : Fin m => c.val < a.L j
  have hq : a.q c = S.card := rfl
  change S = univ.map (Fin.castLEEmb (site_q_le a c))
  apply eq_of_subset_of_card_le
  · intro j hj
    have hS : univ.map (Fin.castLEEmb (Nat.succ_le_of_lt j.isLt)) ⊆ S := by
      rintro i hi
      obtain ⟨k, _, rfl⟩ := mem_map.mp hi
      have hk : (Fin.castLEEmb (Nat.succ_le_of_lt j.isLt) k : Fin m) ≤ j :=
        Nat.le_of_lt_succ k.isLt
      exact mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hj).2.trans_le (site_length_antitone a ha hk)⟩
    have hcard := card_le_card hS
    rw [card_map, card_fin, ← hq] at hcard
    exact mem_map.mpr ⟨⟨j.val, hcard⟩, mem_univ _, Fin.ext rfl⟩
  · rw [card_map, card_fin, hq]

private theorem chernFactor_mul_geom {R : Type*} [CommRing R] (z : R) :
    chernFactor z * PowerSeries.mk (z ^ ·) = 1 := by
  ext1 i
  cases i with
  | zero => simp [chernFactor]
  | succ i =>
    simp [chernFactor, sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      pow_succ']

private theorem completeSeries_eq_prod_geometric {R : Type*} [CommRing R] {q : ℕ}
    (u : Fin q → R) : completeSeries u = ∏ i, PowerSeries.mk (u i ^ ·) := by
  have h : (∏ i, chernFactor (u i)) * (∏ i, PowerSeries.mk (u i ^ ·)) = 1 := by
    rw [← prod_mul_distrib]
    simp [chernFactor_mul_geom]
  calc
    _ = ((∏ i, chernFactor (u i)) * (∏ i, PowerSeries.mk (u i ^ ·))) * completeSeries u := by
      rw [h, one_mul]
    _ = _ := by rw [mul_right_comm, prod_chernFactor_mul_completeSeries, one_mul]

/-- The reciprocal Chern series of the `q_c`-th tower flag bundle in its formal roots. -/
def siteReciprocal {n m : ℕ} (a : ExtractionData n m) (c : Fin n) :
    PowerSeries (MovePolynomial m) :=
  completeSeries fun j : Fin (a.q c) => MvPolynomial.X (j.castLE (site_q_le a c))

/-- Each reciprocal series in the site identity cancels the Chern factors of its flag prefix. -/
theorem siteReciprocal_mul_chernFactors {n m : ℕ} (a : ExtractionData n m) (c : Fin n) :
    (∏ j : Fin (a.q c), chernFactor (MvPolynomial.X (R := WeightPoly)
      (j.castLE (site_q_le a c)))) * siteReciprocal a c = 1 :=
  prod_chernFactor_mul_completeSeries _

/-- The paper's site denominator identity: a product over the moves becomes the product
of the reciprocal Chern series of the flag prefixes, one per site. -/
theorem prod_H_eq_prod_siteReciprocal {n m : ℕ} (a : ExtractionData n m) (ha : Monotone a.b) :
    (∏ j : Fin m, H (n := n) (a.L j) (MvPolynomial.X (R := WeightPoly) j)) =
      ∏ c : Fin n, PowerSeries.toMvPowerSeries c (siteReciprocal a c) := by
  simp_rw [H_eq_prod_geometric]
  rw [prod_comm]
  refine prod_congr rfl fun c _ => ?_
  rw [← map_prod, ← prod_filter, site_reaching_eq_prefix a ha, prod_map,
    siteReciprocal, completeSeries_eq_prod_geometric]
  rfl

/-- At `u = 0`, the site series is the row-flag Chern series `P_(p_c)` times the
reciprocal series of the tower flag prefix `W_(q_c)`. -/
def siteClassSeries {n m : ℕ} (a : ExtractionData n m) (c : Fin n) :
    PowerSeries (MovePolynomial m) :=
  PowerSeries.map MvPolynomial.C (P (a.p c) : PowerSeries WeightPoly) * siteReciprocal a c

/-- The tower insertion for `[t^γ](G/η)(x,0)`, before multiplying by the residue numerator
`D`. It is a polynomial because each site contributes just one coefficient. -/
def siteTowerPolynomial {n m : ℕ} (a : ExtractionData n m) (γ : Fin n →₀ ℕ) :
    MovePolynomial m :=
  B n a.b * ∏ c, PowerSeries.coeff (γ c) (siteClassSeries a c)

private theorem map_toMvPowerSeries_site {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {n : ℕ} (c : Fin n) (p : PowerSeries R) :
    MvPowerSeries.map f (PowerSeries.toMvPowerSeries c p) =
      PowerSeries.toMvPowerSeries c (PowerSeries.map f p) := by
  simp only [PowerSeries.toMvPowerSeries_apply, PowerSeries.map]
  exact (MvPowerSeries.rename_map (fun _ : Unit => c) f p).symm

private theorem coe_atSite {n : ℕ} (c : Fin n) (f : Polynomial WeightPoly) :
    (atSite c f : SiteSeries n) = PowerSeries.toMvPowerSeries c (f : PowerSeries WeightPoly) := by
  change (MvPolynomial.coeToMvPowerSeries.ringHom.comp (atSite c)) f =
    ((PowerSeries.toMvPowerSeries c).toRingHom.comp Polynomial.coeToPowerSeries.ringHom) f
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    change (atSite c (Polynomial.C a) : SiteSeries n) =
      PowerSeries.toMvPowerSeries c (↑(Polynomial.C a) : PowerSeries WeightPoly)
    have h : atSite c (Polynomial.C a) = MvPolynomial.C a := by simp [atSite]
    rw [h, MvPolynomial.coe_C, Polynomial.coe_C, PowerSeries.toMvPowerSeries_apply]
    exact (MvPowerSeries.rename_C _ a).symm
  · simp [atSite, Polynomial.coeToPowerSeries.ringHom_apply]

private theorem specialize_P (p : ℕ) : Polynomial.map specializeUZero (P p) = P p := by
  simp [P, Polynomial.map_prod, specializeUZero, xVar]

private theorem specialize_Qwc {n m : ℕ} (w : Fin n → Fin n) (h : Fin m → Fin n) (c : Fin n) :
    Polynomial.map specializeUZero (Qwc w h c) = 1 := by
  simp [Qwc, Qw, Q, Polynomial.map_prod, specializeUZero, vVar, uVar]

private def sitePSeries {n m : ℕ} (a : ExtractionData n m) : SiteSeries n :=
  ∏ c, PowerSeries.toMvPowerSeries c (P (a.p c) : PowerSeries WeightPoly)

private theorem map_sitePSeries {m n : ℕ} (a : ExtractionData n m) :
    MvPowerSeries.map specializeUZero (sitePSeries a) = sitePSeries a := by
  simp only [sitePSeries, map_prod, map_toMvPowerSeries_site, ← Polynomial.polynomial_map_coe,
    specialize_P]

private theorem map_siteFactors {m n : ℕ} (w : Fin n → Fin n) (r : Fin m → ℕ)
    (h : Fin m → Fin n) :
    MvPowerSeries.map specializeUZero (siteFactors w r h : SiteSeries n) =
      sitePSeries (ExtractionData.ofTypes n r) := by
  rw [siteFactors, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_prod,
    sitePSeries]
  refine prod_congr rfl fun c _ => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, coe_atSite, map_toMvPowerSeries_site,
    ← Polynomial.polynomial_map_coe, Polynomial.map_mul, specialize_P, specialize_Qwc, mul_one]

private theorem residueSeries_mul_mapC {n m : ℕ} (b : Fin m → ℕ) (p : SiteSeries n)
    (F : MvPowerSeries (Fin n) (MovePolynomial m)) :
    residueSeries b (MvPowerSeries.map MvPolynomial.C p * F) = p * residueSeries b F := by
  ext1 d
  simp only [MvPowerSeries.coeff_mul, coeff_residueSeries, MvPowerSeries.coeff_map, map_sum]
  refine sum_congr rfl fun e _ => ?_
  change residue b (algebraMap WeightPoly (MovePolynomial m) _ * _) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The second-alphabet specialization of the normalized spectral series is the residue
of the actual tower insertion, coefficient by coefficient. -/
theorem specialize_spectralRhs_coeff {n m : ℕ} (w : Fin n → Fin n) (r : Fin m → ℕ)
    (h : Fin m → Fin n) (ha : Monotone (ExtractionData.ofTypes n r).b) (γ : Fin n →₀ ℕ) :
    let a := ExtractionData.ofTypes n r
    specializeUZero (MvPowerSeries.coeff γ (spectralRhs w r h)) =
      specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ)) := by
  let a := ExtractionData.ofTypes n r
  change _ = specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ))
  rw [← MvPowerSeries.coeff_map, spectralRhs, map_mul, map_siteFactors, ← map_sitePSeries a,
    ← map_mul, MvPowerSeries.coeff_map, ← residueSeries_mul_mapC, coeff_residueSeries]
  have he : MvPowerSeries.map MvPolynomial.C (sitePSeries a) * spectralIntegrand n r =
      MvPowerSeries.C (D a.b * B n a.b) *
        ∏ c, PowerSeries.toMvPowerSeries c (siteClassSeries a c) := by
    change _ * (MvPowerSeries.C (D a.b * B n a.b) * ∏ j, H (a.L j) (MvPolynomial.X j)) = _
    rw [prod_H_eq_prod_siteReciprocal a ha, mul_left_comm]
    congr 1
    simp only [sitePSeries, map_prod, map_toMvPowerSeries_site, siteClassSeries, map_mul,
      prod_mul_distrib]
  rw [he, MvPowerSeries.coeff_C_mul, coeff_prod_siteSeries, siteTowerPolynomial, mul_assoc]

/-- For a word beginning with `1`, Proposition 3.3 gives the coefficient of the specialized
spectral weight as the specialized canonical factor times the residue of the tower insertion. -/
theorem specialize_spectralWeight_coeff {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (γ : Fin n →₀ ℕ) :
    let a := extractionData w
    specializeUZero ((G w).coeff γ) = specializeUZero (eta w) *
      specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ)) := by
  let r (j : Fin (canonicalMoves w).length) := ((canonicalMoves w).get j).r
  let h (j : Fin (canonicalMoves w).length) := ((canonicalMoves w).get j).h
  have he := prop_full hn ψ hψ G hG w hw
  change (G w : SiteSeries n) = MvPowerSeries.C (eta w) * spectralRhs w r h at he
  have hh := congrArg (fun F : SiteSeries n => specializeUZero (MvPowerSeries.coeff γ F)) he
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_C_mul, map_mul,
    specialize_spectralRhs_coeff _ _ _ (Birational.canonical_valid hn w).1] at hh
  exact hh

private theorem map_siteReciprocal {n m : ℕ} (a : ExtractionData n m) (c : Fin n)
    (f : WeightPoly →+* WeightPoly) :
    PowerSeries.map (MvPolynomial.map f) (siteReciprocal a c) = siteReciprocal a c := by
  rw [siteReciprocal, completeSeries_eq_prod_geometric, map_prod]
  refine prod_congr rfl fun j _ => ?_
  ext1 k
  simp

private theorem map_siteClassSeries {n m : ℕ} (a : ExtractionData n m) (c : Fin n)
    (f : WeightPoly →+* WeightPoly) (hx : ∀ i < n - 1, f (xVar (i + 1)) = xVar (i + 1)) :
    PowerSeries.map (MvPolynomial.map f) (siteClassSeries a c) = siteClassSeries a c := by
  rw [siteClassSeries, map_mul, map_siteReciprocal]
  congr 1
  ext1 k
  have hP : Polynomial.map f (P (a.p c)) = P (a.p c) := by
    rw [P, Polynomial.map_prod]
    refine prod_congr rfl fun i hi => ?_
    have hn : i < n - 1 := (mem_range.mp hi).trans_le (site_p_le_rows a c)
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, hx i hn]
  have hp : PowerSeries.map f (P (a.p c) : PowerSeries WeightPoly) =
      (P (a.p c) : PowerSeries WeightPoly) := by
    rw [← Polynomial.polynomial_map_coe, hP]
  have hh := congrArg (PowerSeries.coeff k) hp
  simpa only [PowerSeries.coeff_map, MvPolynomial.map_C] using congrArg MvPolynomial.C hh

private theorem map_siteTowerPolynomial {n m : ℕ} (a : ExtractionData n m) (γ : Fin n →₀ ℕ)
    (f : WeightPoly →+* WeightPoly) (hx : ∀ i < n - 1, f (xVar (i + 1)) = xVar (i + 1)) :
    MvPolynomial.map f (siteTowerPolynomial a γ) = siteTowerPolynomial a γ := by
  have hs (c : Fin n) : MvPolynomial.map f (PowerSeries.coeff (γ c) (siteClassSeries a c)) =
      PowerSeries.coeff (γ c) (siteClassSeries a c) := by
    rw [← PowerSeries.coeff_map, map_siteClassSeries a c f hx]
  rw [siteTowerPolynomial, map_mul, map_prod]
  simp only [hs]
  congr 1
  rw [B, map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hn : i < n - 1 := (mem_range.mp hi).trans_le (Nat.sub_le ..)
  simp only [map_add, MvPolynomial.map_X, MvPolynomial.map_C, hx i hn]

/-- The tower insertion contains no second-alphabet coefficients. -/
theorem specialize_siteTowerPolynomial {n m : ℕ} (a : ExtractionData n m)
    (γ : Fin n →₀ ℕ) :
    MvPolynomial.map specializeUZero (siteTowerPolynomial a γ) = siteTowerPolynomial a γ := by
  apply map_siteTowerPolynomial
  intro i _
  simp [specializeUZero, xVar]

/-- At zero column roots the residue selects precisely the width coefficient of the
explicit insertion multiplied by the incoming differences `D`. -/
theorem specialize_residue_siteTowerPolynomial {n m : ℕ} (a : ExtractionData n m)
    (γ : Fin n →₀ ℕ) :
    specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ)) =
      (D a.b * siteTowerPolynomial a γ).coeff (Finsupp.equivFunOnFinite.symm a.b) := by
  rw [specializeUZero_residue, ← MvPolynomial.coeff_map, map_mul, specialize_siteTowerPolynomial]
  simp only [D, map_prod, map_sub, MvPolynomial.map_X]

/-- The direct polynomial coefficient formula for the specialized spectral coefficient,
with the specialized canonical rate factor on the outside. -/
theorem specialize_spectralWeight_coeff_eq_extract {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (γ : Fin n →₀ ℕ) :
    let a := extractionData w
    specializeUZero ((G w).coeff γ) = specializeUZero (eta w) *
      (D a.b * siteTowerPolynomial a γ).coeff (Finsupp.equivFunOnFinite.symm a.b) := by
  rw [specialize_spectralWeight_coeff hn ψ hψ G hG w hw, specialize_residue_siteTowerPolynomial]

/-- The extracted coefficients assemble into the actual specialized site-polynomial
quotient by `η`. No polynomiality of the original formal residue is assumed. -/
theorem exists_specializedSpectralQuotient {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    let a := extractionData w
    ∃ Q : SitePoly n, specializeSiteUZero (G w) = MvPolynomial.C (specializeUZero (eta w)) * Q ∧
      ∀ γ, Q.coeff γ =
        (D a.b * siteTowerPolynomial a γ).coeff (Finsupp.equivFunOnFinite.symm a.b) := by
  classical
  let a := extractionData w
  let q (γ : Fin n →₀ ℕ) :=
    (D a.b * siteTowerPolynomial a γ).coeff (Finsupp.equivFunOnFinite.symm a.b)
  have he (γ : Fin n →₀ ℕ) : specializeUZero ((G w).coeff γ) =
      specializeUZero (eta w) * q γ :=
    specialize_spectralWeight_coeff_eq_extract hn ψ hψ G hG w hw γ
  let Q : SitePoly n := ∑ γ ∈ (G w).support, MvPolynomial.monomial γ (q γ)
  have hQ (γ : Fin n →₀ ℕ) : Q.coeff γ = q γ := by
    change (∑ d ∈ (G w).support, MvPolynomial.monomial d (q d)).coeff γ = q γ
    rw [MvPolynomial.coeff_sum, sum_eq_single γ]
    · simp
    · intro d _ hd
      simp [MvPolynomial.coeff_monomial, hd]
    · intro hg
      have hz : (G w).coeff γ = 0 := by simpa [MvPolynomial.mem_support_iff] using hg
      have heq := he γ
      rw [hz, map_zero] at heq
      have hq := (mul_eq_zero.mp heq.symm).resolve_left (specializeUZero_eta_ne_zero w)
      simp [hq]
  refine ⟨Q, ?_, hQ⟩
  ext1 γ
  rw [specializeSiteUZero, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hQ, he]

/-- At zero column roots, the universal tower moment of each move monomial contributes
only its constant coefficient. This converts any specialized residue to a finite sum
of the actual moments in the tower pushforward formula. -/
theorem specialize_residue_D_mul_eq_sum {n m : ℕ} (a : ExtractionData n m) (ha : a.Valid)
    (g : MovePolynomial m) :
    specializeUZero (residue a.b (D a.b * g)) =
      ∑ v ∈ g.support, specializeUZero (g.coeff v) *
        MvPolynomial.C ((Chow.towerResidue a ha v).constantCoeff) := by
  rw [Tower.residue_D_mul a ha g, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_mul, MvPolynomial.map_eval₂Hom]
  have hz (k : Fin (n - 1)) : specializeUZero (uVar (k.val + 1)) = 0 := by
    simp [specializeUZero, uVar]
  simp only [hz, MvPolynomial.eval₂Hom_zero'_apply, RingHom.comp_apply]
  congr 1
  rw [show MvPolynomial.C ((Chow.towerResidue a ha v).constantCoeff) =
    ((Chow.towerResidue a ha v).constantCoeff : WeightPoly) by simp, map_intCast]

/-- The coefficient of the reduced spectral weight in the form of a sum over move monomials
of the tower insertion, weighted by the zero-column moments. -/
theorem siteTowerPolynomial_residue_eq_sum {n m : ℕ} (a : ExtractionData n m) (ha : a.Valid)
    (γ : Fin n →₀ ℕ) :
    let g := siteTowerPolynomial a γ
    specializeUZero (residue a.b (D a.b * g)) =
      ∑ v ∈ g.support,
        g.coeff v * MvPolynomial.C ((Chow.towerResidue a ha v).constantCoeff) := by
  intro g
  rw [specialize_residue_D_mul_eq_sum a ha g]
  refine sum_congr rfl fun v _ => ?_
  rw [← MvPolynomial.coeff_map, show MvPolynomial.map specializeUZero g = g from
    specialize_siteTowerPolynomial a γ]

private def siteRowIndex (n : ℕ) (i : Fin (n - 1)) : ℕ ⊕ ℕ := Sum.inl (i.val + 1)

private def restrictSiteRows (n : ℕ) : WeightPoly →+* MvPolynomial (Fin (n - 1)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim
    (fun p => if hp : 0 < p ∧ p < n then MvPolynomial.X ⟨p - 1, by omega⟩ else 0)
    (fun _ => 0))

private def projectSiteRows (n : ℕ) : WeightPoly →+* WeightPoly :=
  (MvPolynomial.rename (siteRowIndex n)).toRingHom.comp (restrictSiteRows n)

private theorem projectSiteRows_xVar {n i : ℕ} (hi : i < n - 1) :
    projectSiteRows n (xVar (i + 1)) = xVar (i + 1) := by
  have h : 0 < i + 1 ∧ i + 1 < n := by omega
  simp [projectSiteRows, restrictSiteRows, xVar, siteRowIndex, h]

private theorem siteTowerCoefficient_rowSupport {n m : ℕ} (a : ExtractionData n m)
    (γ : Fin n →₀ ℕ) (d : Fin m →₀ ℕ) :
    MvPolynomial.rename (siteRowIndex n) (restrictSiteRows n ((siteTowerPolynomial a γ).coeff d)) =
      (siteTowerPolynomial a γ).coeff d := by
  change projectSiteRows n ((siteTowerPolynomial a γ).coeff d) = _
  rw [← MvPolynomial.coeff_map, map_siteTowerPolynomial a γ _ (fun _ => projectSiteRows_xVar)]

/-- The extraction giving the reduced specialized coefficient uses only the displayed
first-alphabet variables. -/
theorem usesOnlyX_siteTowerExtraction {n m : ℕ} (a : ExtractionData n m) (γ : Fin n →₀ ℕ) :
    FlagInputs.UsesOnlyX n ((D a.b * siteTowerPolynomial a γ).coeff
      (Finsupp.equivFunOnFinite.symm a.b)) := by
  let d := Finsupp.equivFunOnFinite.symm a.b
  let g := D a.b * siteTowerPolynomial a γ
  have hg : MvPolynomial.map (projectSiteRows n) g = g := by
    change MvPolynomial.map (projectSiteRows n) (D a.b * siteTowerPolynomial a γ) =
      D a.b * siteTowerPolynomial a γ
    rw [map_mul, map_siteTowerPolynomial a γ _ (fun _ => projectSiteRows_xVar)]
    simp only [D, map_prod, map_sub, MvPolynomial.map_X]
  have hcoef : MvPolynomial.rename (siteRowIndex n) (restrictSiteRows n (g.coeff d)) =
      g.coeff d := by
    change projectSiteRows n (g.coeff d) = g.coeff d
    rw [← MvPolynomial.coeff_map, hg]
  change FlagInputs.UsesOnlyX n (g.coeff d)
  rw [← hcoef]
  intro i hi
  obtain ⟨j, _, rfl⟩ := MvPolynomial.mem_vars_rename (siteRowIndex n) _ hi
  exact ⟨j.val + 1, rfl, by omega, by have := j.isLt; omega⟩

/-- The residue polynomial obtained from the one-flag tower uses only the displayed
first-alphabet variables. -/
theorem usesOnlyX_specialize_siteResidue {n m : ℕ} (a : ExtractionData n m)
    (γ : Fin n →₀ ℕ) :
    FlagInputs.UsesOnlyX n (specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ))) := by
  rw [specialize_residue_siteTowerPolynomial]
  exact usesOnlyX_siteTowerExtraction a γ

open AlgebraicGeometry Chow

private theorem evalOperators_zero_eq_intCast {X : Scheme} [IsNoetherian X] {k : ℕ}
    (q : MvPolynomial (Fin k) ℤ) :
    evalOperators (fun _ => (0 : AddMonoid.End (Chow.Group X))) q =
      (q.constantCoeff : AddMonoid.End (Chow.Group X)) := by
  have hz (i j : Fin k) : Commute (0 : AddMonoid.End (Chow.Group X)) 0 := Commute.refl _
  rw [← commutingEval_eq_evalOperators _ hz]
  change commutingEval (fun _ => 0) hz q =
    ((Int.castRingHom (AddMonoid.End (Chow.Group X))).comp MvPolynomial.constantCoeff) q
  apply DFunLike.congr_fun _ q
  apply MvPolynomial.ringHom_ext
  · intro z
    change commutingEval (fun _ => 0) hz (z : MvPolynomial (Fin k) ℤ) = _
    simp
  · intro i
    simp

/-- The one-flag version of the coefficientwise tower push. The row projection formula
and the zero-column monomial moments suffice to identify the push of the insertion with
its specialized residue acting on the original base class. -/
theorem push_siteTowerPolynomial_zeroColumns {n m : ℕ} (a : ExtractionData n m) (ha : a.Valid)
    (γ : Fin n →₀ ℕ) {S Y : Scheme} [IsNoetherian S] [IsNoetherian Y]
    (u : MovePolynomial m →+* AddMonoid.End (Chow.Group Y))
    (v : WeightPoly →+* AddMonoid.End (Chow.Group S))
    (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S)
    (hr : ∀ (p : Fin (n - 1)) ξ, push (u (MvPolynomial.C (xVar (p.val + 1))) ξ) =
      v (xVar (p.val + 1)) (push ξ))
    (hm : ∀ d ξ, push (orderedPowers (fun j => u (MvPolynomial.X j)) d (pull ξ)) =
      evalOperators (fun _ => 0) (towerResidue a ha d) ξ)
    (ξ : Chow.Group S) :
    push (u (siteTowerPolynomial a γ) (pull ξ)) =
      v (specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ))) ξ := by
  let g := siteTowerPolynomial a γ
  let f : MvPolynomial (Fin (n - 1)) ℤ →+* WeightPoly :=
    (MvPolynomial.rename (siteRowIndex n)).toRingHom
  have hr' (q : MvPolynomial (Fin (n - 1)) ℤ) (b : Chow.Group Y) :
      push (u (MvPolynomial.C (f q)) b) = v (f q) (push b) := by
    apply push_row_coefficients ((u.comp MvPolynomial.C).comp f) (v.comp f) push _ q b
    intro p b
    change push (u (MvPolynomial.C (MvPolynomial.rename (siteRowIndex n) (MvPolynomial.X p))) b) =
      v (MvPolynomial.rename (siteRowIndex n) (MvPolynomial.X p)) (push b)
    rw [MvPolynomial.rename_X]
    exact hr p b
  have hrow (d : Fin m →₀ ℕ) (b : Chow.Group Y) :
      push (u (MvPolynomial.C (g.coeff d)) b) = v (g.coeff d) (push b) := by
    change push (u (MvPolynomial.C ((siteTowerPolynomial a γ).coeff d)) b) =
      v ((siteTowerPolynomial a γ).coeff d) (push b)
    rw [← siteTowerCoefficient_rowSupport a γ d]
    exact hr' _ b
  have evY (f : (Fin m →₀ ℕ) → AddMonoid.End (Chow.Group Y)) :
      (∑ d ∈ g.support, f d) (pull ξ) = ∑ d ∈ g.support, f d (pull ξ) :=
    AddMonoidHom.finsetSum_apply _ _ _
  have evS (f : (Fin m →₀ ℕ) → AddMonoid.End (Chow.Group S)) :
      (∑ d ∈ g.support, f d) ξ = ∑ d ∈ g.support, f d ξ :=
    AddMonoidHom.finsetSum_apply _ _ _
  change push (u g (pull ξ)) = v (specializeUZero (residue a.b (D a.b * g))) ξ
  conv_lhs => rw [MvPolynomial.as_sum g, map_sum, evY, map_sum]
  rw [siteTowerPolynomial_residue_eq_sum a ha γ, map_sum, evS]
  refine sum_congr rfl fun d _ => ?_
  rw [map_monomial_eq_orderedPowers, map_mul]
  change push (u (MvPolynomial.C (g.coeff d))
    (orderedPowers (fun j => u (MvPolynomial.X j)) d (pull ξ))) =
      v (g.coeff d) (v (MvPolynomial.C (towerResidue a ha d).constantCoeff) ξ)
  rw [hrow, hm, evalOperators_zero_eq_intCast]
  congr 2
  rw [show MvPolynomial.C (towerResidue a ha d).constantCoeff =
    ((towerResidue a ha d).constantCoeff : WeightPoly) by simp, map_intCast]

/-- The site coefficient push in the form of the coefficient-family identity furnished
by the tower theorem. Only the displayed row variables need a projection formula. -/
theorem push_siteTowerPolynomial_of_tower {n m : ℕ} (a : ExtractionData n m) (ha : a.Valid)
    (γ : Fin n →₀ ℕ) {S Y : Scheme} [IsNoetherian S] [IsNoetherian Y]
    (u : MovePolynomial m →+* AddMonoid.End (Chow.Group Y))
    (v : WeightPoly →+* AddMonoid.End (Chow.Group S))
    (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S)
    (hr : ∀ (p : Fin (n - 1)) ξ, push (u (MvPolynomial.C (xVar (p.val + 1))) ξ) =
      v (xVar (p.val + 1)) (push ξ))
    (hm : ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
      push (g.sum fun d ξ => orderedPowers (fun j => u (MvPolynomial.X j)) d (pull ξ)) =
        g.sum fun d ξ => evalOperators (fun _ => 0) (towerResidue a ha d) ξ)
    (ξ : Chow.Group S) :
    push (u (siteTowerPolynomial a γ) (pull ξ)) =
      v (specializeUZero (residue a.b (D a.b * siteTowerPolynomial a γ))) ξ := by
  refine push_siteTowerPolynomial_zeroColumns a ha γ u v pull push hr (fun d b => ?_) ξ
  have h := hm (Finsupp.single d b)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  exact h

end TasepSchubert.Geometry
