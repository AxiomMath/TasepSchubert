/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Cast.Basic
import TasepSchubert.Defs.Schubert
import TasepSchubert.Proof.Maximality

/-!
# The Lam--Williams specialization

A product Schubert expansion specializes to a first-alphabet Schubert expansion: each
second-alphabet factor becomes its nonnegative constant coefficient. The maximal monomial
assertion uses the Kim--Williams input, identifying its quotient by cancellation.
-/

public section

open MvPolynomial
open scoped BigOperators

namespace TasepSchubert

/-- The first-alphabet polynomial is fixed by specializing the second alphabet to zero. -/
private theorem specializeUZero_schubertX {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    specializeUZero (schubertX σ) = schubertX σ := by
  have h : specializeUZero.comp specializeUZero = specializeUZero := by
    apply ringHom_ext
    · intro z
      simp [specializeUZero]
    · rintro (i | i) <;> simp [specializeUZero, xVar]
  exact DFunLike.congr_fun h (doubleSchubert σ)

/-- Zeroing the second alphabet of an ordinary second-alphabet Schubert polynomial retains
exactly the constant coefficient of the corresponding first-alphabet Schubert polynomial. -/
private theorem specializeUZero_schubertU {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    specializeUZero (schubertU σ) = C ((schubertX σ).coeff 0) := by
  have h : (specializeUZero.comp (rename Sum.swap).toRingHom).comp specializeUZero =
      (C.comp constantCoeff).comp specializeUZero := by
    apply ringHom_ext
    · intro z
      simp [specializeUZero]
    · rintro (i | i) <;> simp [specializeUZero, xVar]
  have hσ := DFunLike.congr_fun h (doubleSchubert σ)
  change specializeUZero (schubertU σ) = C (constantCoeff (schubertX σ)) at hσ
  simpa only [constantCoeff_eq] using hσ

/-- Specialize each finite product expansion, multiplying each existing natural coefficient
by the constant coefficient of its second-alphabet Schubert factor. -/
private theorem specializeUZero_of_productPositive (hcoeff : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N))
    (d : (ℕ ⊕ ℕ) →₀ ℕ),
    0 ≤ (schubertX σ).coeff d)
    {n : ℕ} {f : WeightPoly} (hf : SchubertProductPositive n f) :
    SchubertPositive (specializeUZero f) := by
  obtain ⟨N₀, hN₀⟩ := hf
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨m, terms, c, heq⟩ := hN₀ N hN
  let a (j : Fin m) := ((schubertX (terms j).val.2).coeff 0).toNat
  refine ⟨m, fun j => (terms j).val.1, fun j => c j * a j, ?_⟩
  rw [heq, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul, map_mul, specializeUZero_schubertX, specializeUZero_schubertU]
  have hj : (a j : ℤ) = (schubertX (terms j).val.2).coeff 0 :=
    Int.toNat_of_nonneg (hcoeff (terms j).val.2 0)
  rw [← hj, C_eq_natCast]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ac_rfl

/-- Corollary 2.2 follows from Theorem 2.1, Kim--Williams' maximal monomial theorem, and
nonnegativity of the constant coefficients of ordinary Schubert polynomials. -/
theorem cor_lw_of_main (hmain : ∀ {n : ℕ} (_hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)),
    ∃ F : WeightPoly, ψ w = eta w * F ∧
      (∀ a ∈ schubertRatePairs n, ¬jumpRate a.1 a.2 ∣ F) ∧
      ∀ f ∈ [F, ψ w], SchubertProductPositive n f) (hkw : KimWilliamsMonomial)
    (hcoeff : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : (ℕ ⊕ ℕ) →₀ ℕ),
        0 ≤ (schubertX σ).coeff d) : ∀ {n : ℕ} (_hn : 3 ≤ n)
        (ψ : Equiv.Perm (Fin n) → WeightPoly) (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)),
        ∃ F : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * F ∧
          (∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ F) ∧
          SchubertPositive (specializeUZero (ψ w)) ∧ SchubertPositive F := by
  intro n hn ψ hψ w
  obtain ⟨F, heq, _, hexp⟩ := hmain hn ψ hψ w
  obtain ⟨g, hg, hmax⟩ := hkw hn ψ hψ w
  have hs : specializeUZero (ψ w) = specializeUZero (eta w) * specializeUZero F := by
    rw [heq, map_mul]
  have hF : specializeUZero F = g :=
    mul_left_cancel₀ (specializeUZero_eta_ne_zero w) (hs.symm.trans hg)
  exact ⟨specializeUZero F, hs, hF.symm ▸ hmax,
    specializeUZero_of_productPositive hcoeff (hexp _ (by simp)),
    specializeUZero_of_productPositive hcoeff (hexp _ (by simp))⟩

end TasepSchubert
