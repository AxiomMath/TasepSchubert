/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr
public import TasepSchubert.Defs.AffineGeometry
public import TasepSchubert.Defs.Covolume

/-!
# External results on covolume polynomials

These inputs are propositions. In particular, none of the geometric or inequality conclusions
is imposed on the definition of a covolume polynomial.
-/

@[expose] public section

namespace TasepSchubert

/-- Cid-Ruiz–Li–Matherne, Theorem 4.5, for nonzero weights with nonnegative coordinates. -/
@[tasep_schubert "thm_ext_multidegree_covolume"]
def MultidegreeCovolumeInput : Prop :=
  ∀ {ι χ : Type} [Fintype ι] [Fintype χ] (w : ι → χ →₀ ℕ)
    (I : Ideal (MvPolynomial ι ℂ)) (P : MvPolynomial χ ℤ),
    I.IsPrime → AffineGeometry.HasPositiveMultidegree w I P →
      IsCovolume (MvPolynomial.map (Int.castRingHom ℝ) P)

/-- Aluffi, Proposition 2.8 and Corollary 2.12, and Cid-Ruiz–Li–Matherne, Proposition 5.7:
unit exchange for the support and two-coordinate log-concavity for a nonzero covolume. -/
@[tasep_schubert "thm_ext_covolume_coefficients"]
def CovolumeCoefficientsInput : Prop :=
  ∀ {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ), IsCovolume p → p ≠ 0 →
    HasMConvexSupport p ∧ TwoCoordinateLogConcave p

/-- Aluffi, Theorem 2.13: closure under nonnegative real linear substitutions. -/
@[tasep_schubert "thm_ext_covolume_substitution"]
def CovolumeSubstitutionInput : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : MvPolynomial ι ℝ), IsCovolumeOver K p →
    ∀ a : ι → κ → ℝ, (∀ i j, 0 ≤ a i j) →
      IsCovolumeOver K (MvPolynomial.aeval
        (fun i => ∑ j, MvPolynomial.C (a i j) * MvPolynomial.X j) p)

end TasepSchubert
