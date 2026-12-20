/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Defs.ClassicalInputs
public import TasepSchubert.Defs.FlagInputs
import Mathlib.Algebra.MvPolynomial.Degrees
import TasepSchubert.Defs.Moves
import TasepSchubert.Defs.Residue
import TasepSchubert.Proof.Exchange.AllRanks
import TasepSchubert.Proof.Geometry.FlagModels
import TasepSchubert.Proof.Geometry.OneFlagSitePush
import TasepSchubert.Proof.Geometry.SiteLifting
import TasepSchubert.Proof.Geometry.SiteResidue
import TasepSchubert.Proof.SteadyConsequences

/-!
# Theorem 2.5: marked vacancies

The proof of Theorem 2.5 (Section 4.5 of the paper). At `u = 0`, every coefficient of `t^γ`
in the spectral family `G_w` of a steady state is Schubert-positive, and so is its quotient by
`η_w(x, 0)`.

* Up to rotation the first entry of `w` is `1`. Setting `u = 0` in Proposition 3.3, the
  coefficient of `t^γ` is `η_w(x, 0)` times a specialized residue
  (`spectral_positive_of_siteResidues`).
* Take `N` at least `n` plus the degree of this residue, and let only the first flag vary,
  over `F_N` (`oneFlagModel`). The flag of `E` is fixed, so the classes `u_k` are `0` and `V`
  is a trivial bundle. By Lemma 4.2 the residue is the pushforward along the tower
  `π : Y → F_N` of the site insertion (`oneFlag_siteTower_push`). There the factors
  `H_(L_i)(ζ_i)` group by site into `∏_c 1/c(W_(q_c); t_c) = ∏_c c(V/W_(q_c); t_c)`, so the
  insertion is the coefficient of `t^γ` in `c_top(A^*) ∏_c c(U_(p_c)^*; t_c) c(V/W_(q_c); t_c)`
  (`siteInsertion_effective`).
* The bundles `A^*`, `U_(p_c)^*` and `V/W_(q_c)` are quotients of trivial bundles, so
  Lemma 4.3 and properness of `π` make this pushforward effective
  (`oneFlag_ambientResidue_effective`).
* Since `N` is at least `n` plus the degree, the effective class gives a Schubert-positive
  polynomial (`FlagPositivityInput`). This is the quotient by `η_w(x, 0)`.
* `η_w(x, 0)` is a product of the Schubert polynomials `X_r`, so multiplying by it keeps
  Schubert positivity (`SchubertProductInput`).
-/

public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory TasepSchubert.Geometry

/-- Theorem 2.5: at `u = 0` every coefficient of `t^γ` in `G_w` is Schubert-positive, and so
is its quotient by `η_w(x, 0)`. -/
theorem thm_marks_of_inputs (hd : ChernDegeneracyInput.{0}) (hflag : FlagPositivityInput)
    (hmul : SchubertProductInput) : ∀ {n : ℕ} (_hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
        (_hψ : IsSteadyState ψ) (G : Equiv.Perm (Fin n) → SitePoly n) (_hG : IsSpectralFamily ψ G)
        (w : Equiv.Perm (Fin n)) (γ : Fin n →₀ ℕ),
        ∃ F : WeightPoly, specializeUZero ((G w).coeff γ) = specializeUZero (eta w) * F ∧
          SchubertPositive (specializeUZero ((G w).coeff γ)) ∧ SchubertPositive F := by
  intro n hn ψ hψ G hG w γ
  refine spectral_positive_of_siteResidues hmul hn ψ hψ G hG ?_ w γ
  intro v _ d
  let A := extractionData v
  let P := specializeUZero (residue A.b (D A.b * siteTowerPolynomial A d))
  let N := n + P.totalDegree
  let F := oneFlagModel hflag N
  obtain ⟨c, hc⟩ := exists_tautologicalAction F
  have hr : n - 1 ≤ N := by dsimp [N]; omega
  exact (hflag.2.2.1 F c hc P (usesOnlyX_specialize_siteResidue A d) le_rfl
    (oneFlag_ambientResidue_effective hd hn hr v F c hc d)).2

/-- Corollary 2.2: at `u = 0` the steady-state weight `ψ w` is `η_w(x, 0)` times a polynomial
`F` divisible by no `x_p` with `1 ≤ p ≤ n - 1`, and both `ψ w` and `F` are Schubert-positive. -/
theorem cor_lw_of_marks_inputs (hd : ChernDegeneracyInput.{0}) (hflag : FlagPositivityInput)
    (hmul : SchubertProductInput) (hkw : KimWilliamsMonomial) : ∀ {n : ℕ} (_hn : 3 ≤ n)
        (ψ : Equiv.Perm (Fin n) → WeightPoly) (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)),
        ∃ F : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * F ∧
          (∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ F) ∧
          SchubertPositive (specializeUZero (ψ w)) ∧ SchubertPositive F :=
  cor_lw_of_marks (thm_marks_of_inputs hd hflag hmul) cantiniExchange hkw

end TasepSchubert
