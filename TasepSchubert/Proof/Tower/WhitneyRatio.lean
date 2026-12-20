/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.EquivariantInputs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Whitney quotient in the ring of Chow operators

Two filtrations of the same ambient bundle give a ratio of Chern series. The order here is
valid even for a noncommutative coefficient ring: only associativity and cancellation by a
series with constant coefficient one enter the calculation.
-/

public section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow PowerSeries

universe u

/-- The coefficient convolution in the input is the coefficient of the product of series. -/
private theorem coeff_mul_mk {R : Type*} [Semiring R] (A B : ℕ → R) (k : ℕ) :
    coeff k (mk A * mk B) = ∑ i ∈ Finset.range (k + 1), A i * B (k - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- Inverse-family identities give an inverse on the right in the operator series ring. -/
private theorem mul_segre {X : Scheme.{u}} [IsNoetherian X]
    {A S : ℕ → AddMonoid.End (Chow.Group X)}
    (h : AreInverseChernSegre A S) : mk A * mk S = 1 := by
  ext k
  simp [coeff_mul_mk, h.2, coeff_one]

/-- The inverse Chern series of a quotient, computed using a second filtration of its ambient
bundle. For the incidence tower the second filtration is its degree-zero and shifted summands. -/
@[tasep_schubert "lem_geometry_whitney_ratio"]
theorem segre_quotient_of_two_sequences (hIdent : ChernIdentitiesInput.{u})
    {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] {U B V W Q : X.Modules}
    {i : U ⟶ B} {p : B ⟶ V} {j : W ⟶ B} {q : B ⟶ Q} {hip : i ≫ p = 0} {hjq : j ≫ q = 0}
    (h₁ : (ShortComplex.mk i p hip).ShortExact) (h₂ : (ShortComplex.mk j q hjq).ShortExact)
    {CU CB CV CW CQ SU SV SQ : ℕ → AddMonoid.End (Chow.Group X)}
    (hU : IsGradedChernAction s U CU) (hB : IsGradedChernAction s B CB)
    (hV : IsGradedChernAction s V CV) (hW : IsGradedChernAction s W CW)
    (hQ : IsGradedChernAction s Q CQ) (hu : AreInverseChernSegre CU SU)
    (hv : AreInverseChernSegre CV SV) (hq : AreInverseChernSegre CQ SQ) :
    mk SQ = mk SV * mk SU * mk CW := by
  have hwhit := (hIdent s).2.2.2
  have e₁ : mk CU * mk CV = mk CB := by
    ext1 k
    simpa only [coeff_mul_mk, coeff_mk] using (hwhit _ _ _ _ h₁ hU hB hV k).symm
  have e₂ : mk CW * mk CQ = mk CB := by
    ext1 k
    simpa only [coeff_mul_mk, coeff_mk] using (hwhit _ _ _ _ h₂ hW hB hQ k).symm
  have cancel (A S : ℕ → AddMonoid.End (Chow.Group X)) (hAS : AreInverseChernSegre A S) :
      IsUnit (mk A) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simpa only [← coeff_zero_eq_constantCoeff, coeff_mk, hAS.1] using isUnit_one
  apply (cancel CV SV hv).mul_right_inj.mp
  apply (cancel CU SU hu).mul_right_inj.mp
  calc
    mk CU * (mk CV * mk SQ) = (mk CW * mk CQ) * mk SQ := by rw [← mul_assoc, e₁, e₂]
    _ = mk CW := by rw [mul_assoc, mul_segre hq, mul_one]
    _ = mk CU * (mk CV * (mk SV * mk SU * mk CW)) := by
      rw [← mul_assoc (mk CV), ← mul_assoc (mk CV), mul_segre hv, one_mul,
        ← mul_assoc, mul_segre hu, one_mul]

end TasepSchubert.Tower
