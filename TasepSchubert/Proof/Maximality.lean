/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Inputs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Lifting monomial maximality from one alphabet

If a rate divided a quotient before specialization, its particle variable would divide the
specialized quotient. In particular the coefficient formula's divisibility, together with
the one-alphabet input of Kim and Williams, gives the maximality part of Theorem 2.1.
-/

public section

namespace TasepSchubert

/-- Specializing a jump rate retains its first variable. -/
@[simp] theorem specializeUZero_jumpRate (p k : ℕ) :
    specializeUZero (jumpRate p k) = xVar p := by
  simp [specializeUZero, jumpRate, xVar, uVar]

/-- The rate product stays nonzero after killing the second alphabet. -/
theorem specializeUZero_eta_ne_zero {n : ℕ} (w : Equiv.Perm (Fin n)) :
    specializeUZero (eta w) ≠ 0 := by
  classical
  simp [eta, particleRate, Finset.prod_ne_zero_iff, xVar, MvPolynomial.X_ne_zero]

/-- Maximality of `η` once polynomial divisibility and the KW monomial factor are available.
This result does not assume the two Schubert expansions or use any Chow theory. -/
theorem no_rate_dvd_quotient (hkw : KimWilliamsMonomial) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    (F : WeightPoly) (heq : ψ w = eta w * F) {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hpk : p + k ≤ n) : ¬jumpRate p k ∣ F := by
  obtain ⟨g, hg, hmax⟩ := hkw hn ψ hψ w
  have hF : specializeUZero F = g := by
    rw [heq, map_mul] at hg
    exact mul_left_cancel₀ (specializeUZero_eta_ne_zero w) hg
  intro hdvd
  have := map_dvd specializeUZero hdvd
  rw [specializeUZero_jumpRate, hF] at this
  exact hmax p (Finset.mem_Icc.mpr ⟨hp, by omega⟩) this

end TasepSchubert
