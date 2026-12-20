/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr
public import TasepSchubert.Defs.Moves
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions
public import Mathlib.RingTheory.MvPowerSeries.Basic
import TasepSchubert.Proof.Encoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Empty canonical code

The initial condition of the spectral system is the formula for the identity.
-/

public section

namespace TasepSchubert.SpectralProof

open scoped BigOperators

/-- At the identity, each rate occurs once for each type between `p` and `h - 2`. -/
private theorem eta_refl {n : ℕ} (hn : 3 ≤ n) :
    eta (Equiv.refl (Fin n)) = identityWeight n := by
  calc
    eta (Equiv.refl (Fin n)) =
        ∏ h ∈ Finset.Icc 1 n, ∏ r ∈ Finset.Icc 1 (h - 2),
          ∏ p ∈ Finset.Icc 1 r, particleRate n p h := by
      unfold eta
      apply Finset.prod_comm'
      intro r h
      by_cases hr : r ∈ Finset.Icc 1 (n - 2)
      · obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
        have hrn : r < n := hr₂.trans_lt (by omega)
        rw [cSet_of_fixesPrefix_succ (fun _ _ => rfl) ⟨hr₁, hrn⟩]
        simp only [Finset.mem_Icc]
        omega
      · simp only [Finset.mem_Icc] at hr ⊢
        omega
    _ = identityWeight n := by
      unfold identityWeight
      apply Finset.prod_congr rfl
      intro h _
      calc
        _ = ∏ p ∈ Finset.Icc 1 (h - 1), ∏ r ∈ Finset.Icc p (h - 2),
            particleRate n p h := by
          apply Finset.prod_comm'
          intro r p
          simp only [Finset.mem_Icc]
          omega
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          have hp' := Finset.mem_Icc.mp hp
          rw [Finset.prod_const, Nat.card_Icc, show h - 2 + 1 - p = h - p - 1 by omega]

/-- The empty residue applied coefficientwise to the constant series `1` leaves it unchanged. -/
private theorem residueSeries_empty_one {n : ℕ} (b : Fin 0 → ℕ) :
    residueSeries b 1 = (1 : SiteSeries n) := by
  have h : residue b 1 = 1 := by
    have hmon : MvPolynomial.monomial 0 (1 : WeightPoly) = (1 : MovePolynomial 0) := by simp
    rw [← hmon, residue_monomial, Fintype.prod_empty, mul_one]
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_residueSeries, MvPowerSeries.coeff_one]
  split
  · exact h
  · exact map_zero _

/-- With no moves, the identity suffix at site `c` uses the `u` subscripts `1` through `n-c-1`. -/
private theorem siteFactors_empty {n : ℕ} (r : Fin 0 → ℕ) (h : Fin 0 → Fin n) :
    siteFactors (Equiv.refl (Fin n)) r h = initialSiteFactors n := by
  unfold siteFactors initialSiteFactors
  apply Finset.prod_congr rfl
  intro c _
  simp only [ExtractionData.p, ExtractionData.q, Finset.univ_eq_empty,
    Finset.filter_empty, Finset.card_empty, Nat.add_zero, Nat.sub_zero, Qwc, Qw,
    Finset.prod_empty, one_mul, Equiv.refl_apply, map_mul, P, map_prod]
  congr 1
  · simp [atSite, xVar]
  · -- Reindex the suffix sites by their zero-based `u` subscripts.
    apply Finset.prod_bij (fun (i : Fin n) _ => n - 1 - i.val)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
      rw [Finset.mem_range]
      have := i.isLt
      omega
    · intro i _ j _ hij
      have := i.isLt
      have := j.isLt
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨n - 1 - k, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · intro i _
      have hk : n + 1 - (i.val + 1) = n - 1 - i.val + 1 := by
        have := i.isLt
        omega
      simp [Q, vVar, hk, uVar, atSite]

/-- The full coefficient formula holds for the identity word. -/
@[tasep_schubert "lem_coeff_empty"]
theorem emptyFormula {n : ℕ} (hn : 3 ≤ n) {ψ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) {G : Equiv.Perm (Fin n) → SitePoly n} (hG : IsSpectralFamily ψ G) :
    let v := Equiv.refl (Fin n)
    let ms := canonicalMoves v
    (G v : SiteSeries n) = MvPowerSeries.C (eta v) *
      spectralRhs v (fun i : Fin ms.length => (ms.get i).r) (fun i => (ms.get i).h) := by
  have hempty (r : Fin 0 → ℕ) (h : Fin 0 → Fin n) :
      spectralRhs (Equiv.refl (Fin n)) r h = (initialSiteFactors n : SiteSeries n) := by
    rw [spectralRhs, siteFactors_empty]
    simp only [spectralIntegrand, D, B, Fintype.prod_empty, mul_one, map_one,
      residueSeries_empty_one]
  dsimp only
  rw [canonicalMoves_refl, hG.base, hψ.1, ← eta_refl hn, hempty]
  change MvPolynomial.coeToMvPowerSeries.ringHom (_ * _) = _
  rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
  rfl

end TasepSchubert.SpectralProof
