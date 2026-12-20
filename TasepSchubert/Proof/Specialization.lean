/-
Copyright (c) 2026 TasepSchubert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TasepSchubert Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TasepSchubert.Defs.Moves
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Multiset.MapFold
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Specializing the residue formula

The constant site coefficient gives the ordinary extraction. Setting the second alphabet to zero
then reduces that residue to an ordinary coefficient in the auxiliary move variables.
-/

public section

open scoped BigOperators

namespace TasepSchubert

/-- At `t = 0`, the full extraction specializes to the ordinary extraction. -/
@[simp] theorem constantCoeff_spectralRhs {m n : ℕ} (w : Fin n → Fin n) (r : Fin m → ℕ)
    (h : Fin m → Fin n) : MvPowerSeries.constantCoeff (spectralRhs w r h) = formulaRhs n r := by
  have hAt (c : Fin n) (f : Polynomial WeightPoly) : (atSite c f).constantCoeff = f.eval 0 := by
    simp [atSite, Polynomial.hom_eval₂, Polynomial.coeff_zero_eq_eval_zero]
  have hSites : MvPowerSeries.constantCoeff (siteFactors w r h : SiteSeries n) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq]
    simp [siteFactors, hAt, P, Qwc, Qw, Q, map_prod]
  rw [spectralRhs, map_mul, hSites, one_mul, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_residueSeries, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [spectralIntegrand, formulaRhs, map_prod]

/-- The second-alphabet generators evaluate to zero. -/
private theorem uVar_at_zero (k : ℕ) : specializeUZero (uVar k) = 0 := by
  simp [specializeUZero, uVar]

/-- After specialization, exactly the cutoff power contributes to a single residue. -/
private theorem residuePower_at_zero (b d : ℕ) :
    specializeUZero (residuePower b (fun k => uVar (k.val + 1)) d) = if d = b then 1 else 0 := by
  rcases lt_trichotomy d b with hd | rfl | hd
  · simp [residuePower_of_lt _ hd, ne_of_lt hd]
  · simp [residuePower_of_le _ le_rfl]
  · rw [residuePower_of_le _ hd.le, ite_eq_right (ne_of_gt hd)]
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hd)
    rw [he]
    classical
    simp only [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_def, MvPolynomial.eval_X, uVar_at_zero, Multiset.map_const',
      Multiset.prod_replicate]
    exact Finset.sum_eq_zero fun s _ => zero_pow (s.property.symm ▸ Nat.succ_ne_zero e)

/-- After setting `u = 0`, the residue is the coefficient at the width exponent vector,
with that coefficient also specialized if the input polynomial depends on `u`. -/
theorem specializeUZero_residue {m : ℕ} (b : Fin m → ℕ) (f : MovePolynomial m) :
    specializeUZero (residue b f) =
      specializeUZero (f.coeff (Finsupp.equivFunOnFinite.symm b)) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial d a =>
    have hd : (∀ j, d j = b j) ↔ d = Finsupp.equivFunOnFinite.symm b := by
      simp only [Finsupp.ext_iff, Finsupp.equivFunOnFinite_symm_apply_apply]
    simp only [residue_monomial, map_mul, map_prod, residuePower_at_zero, Fintype.prod_ite_zero,
      Finset.prod_const_one, hd, MvPolynomial.coeff_monomial]
    split <;> simp_all

/-- Setting `u = 0` in the ordinary extraction gives the coefficient of `DB` at the widths. -/
theorem specializeUZero_formulaRhs {m : ℕ} (n : ℕ) (r : Fin m → ℕ) :
    let b := (ExtractionData.ofTypes n r).b
    specializeUZero (formulaRhs n r) = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) := by
  intro b
  suffices h : MvPolynomial.map specializeUZero (D b * B n b) = D b * B n b by
    rw [formulaRhs, specializeUZero_residue, ← MvPolynomial.coeff_map, h]
  have hx (p : ℕ) : specializeUZero (xVar p) = xVar p := by
    simp [specializeUZero, xVar]
  simp only [D, B, map_mul, map_prod, map_add, map_sub, MvPolynomial.map_X, MvPolynomial.map_C, hx]

/-- The full spectral identity implies the ordinary formula and its one-alphabet version,
using only the constant coefficient of the supplied spectral weight. -/
theorem formula_of_spectralRhs {m n : ℕ} (w : Fin n → Fin n) (r : Fin m → ℕ)
    (h : Fin m → Fin n) (G : SitePoly n) (ψ η : WeightPoly) (hG : G.coeff 0 = ψ)
    (hspec : (G : SiteSeries n) = MvPowerSeries.C η * spectralRhs w r h) :
    let b := (ExtractionData.ofTypes n r).b
    ∃ F : WeightPoly, ψ = η * F ∧ F = formulaRhs n r ∧
      specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) := by
  refine ⟨formulaRhs n r, ?_, rfl, specializeUZero_formulaRhs n r⟩
  rw [← hG, ← MvPolynomial.coeff_coe, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa only [map_mul, MvPowerSeries.constantCoeff_C, constantCoeff_spectralRhs] using
    congrArg MvPowerSeries.constantCoeff hspec

end TasepSchubert

end
