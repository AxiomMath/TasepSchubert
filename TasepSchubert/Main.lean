/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Bridge.ChernIdentities
public import TasepSchubert.Bridge.ChernOperators
public import TasepSchubert.Proof.DividedDifference
public import TasepSchubert.Proof.DominantSchubert
public import TasepSchubert.Proof.Eta
public import TasepSchubert.Proof.Exchange.AllRanks
public import TasepSchubert.Proof.Geometry.MainOrdinary
public import TasepSchubert.Proof.Geometry.Marks
public import TasepSchubert.Proof.LamWilliams
public import TasepSchubert.Proof.SpectralFormula
public import TasepSchubert.Proof.Tower.Effective
public import TasepSchubert.Proof.Tower.Main

/-!
# The numbered results

* Theorem 2.1: `thm_main_ordinary_of_inputs`, from the Kim–Williams maximal monomial theorem,
  Fulton's class of a degeneracy scheme, and positivity of effective classes on flag varieties.
* Corollary 2.2: `cor_lw_of_inputs`, from the same three facts and nonnegativity of the
  coefficients of Schubert polynomials.
* Theorem 2.5: `thm_marks_of_inputs`, from Fulton's class of a degeneracy scheme, positivity of
  effective classes on flag varieties, and nonnegativity of Schubert structure constants.
* Proposition 3.1: `prop_formula`.
* Proposition 3.3: `prop_full`.
* Lemma 3.4: `lem_dd`.
* Lemma 4.2: `lem_tower`.
* Lemma 4.3: `lem_effect_of_degeneracy`, from Fulton's class of a degeneracy scheme.
* Lemma 4.4: `lem_eta`.

The cited facts that are proved here are `cantiniStationarity`, `cantiniExchange`,
`doubleSchubert_dominant`, `fulton_chern_operators`, and `fulton_chern_identities`.
-/

public section

namespace TasepSchubert

/-- Fulton, *Intersection Theory*, §§3.1–3.2 and Theorem 3.2(a): the Chern operators exist and
vanish above the rank. -/
theorem fulton_chern_operators : ChernOperatorsInput.{0} := Bridge.chernOperatorsInput

/-- Fulton, *Intersection Theory*, Theorem 3.2(b)–(e): commutativity, proper projection, flat
pullback, and the Whitney sum formula. -/
theorem fulton_chern_identities.{u} : ChernIdentitiesInput.{u} :=
  Bridge.chernIdentitiesInput

/-- Corollary 2.2, derived from Theorem 2.1 as in the paper: set the second alphabet to zero,
using nonnegativity of the coefficients of ordinary Schubert polynomials, and identify the
largest monomial factor by the Kim–Williams theorem. -/
theorem cor_lw_of_inputs (hkw : KimWilliamsMonomial) (hd : ChernDegeneracyInput.{0})
    (hflag : FlagPositivityInput)
    (hcoeff : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : (ℕ ⊕ ℕ) →₀ ℕ),
      0 ≤ (schubertX σ).coeff d)
    {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * F ∧
      (∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ F) ∧
      SchubertPositive (specializeUZero (ψ w)) ∧ SchubertPositive F :=
  cor_lw_of_main (@thm_main_ordinary_of_inputs hkw hd hflag) hkw hcoeff hn ψ hψ w

/-- Lemma 3.4: weighted divided differences equal the residue of the reflected polynomial
against the geometric series, over any commutative ring. -/
theorem lem_dd {A : Type*} [CommRing A] {n : ℕ} (r : Fin n) (_hr : 1 ≤ r.val)
    (_hrn : r.val + 2 ≤ n) (a : ℕ → A) (f : Polynomial A) (hf : f.natDegree ≤ n - 1) :
    (chainDD r.val (chainInput r a f) : MvPowerSeries (Fin n) A) =
      (chainDenominator r a : MvPowerSeries (Fin n) A) * ddRhs n r.val a f :=
  DividedDifference.chainDD_residue r a f hf

/-- Lemma 4.3 from Fulton's class of a general degeneracy scheme: the Chern operators it also
uses are `fulton_chern_operators`. -/
theorem lem_effect_of_degeneracy (hd : ChernDegeneracyInput.{0})
    {X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsNoetherian X]
    (s : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ)) [AlgebraicGeometry.Smooth s]
    (hX : Chow.IsProjectiveMorphism s) (F : X.Modules) (r : ℕ) (hF : Chow.HasRank F r)
    (hgen : Chow.IsGloballyGenerated F) :
    ∃ C : ℕ → AddMonoid.End (Chow.Group X), Chow.IsChernFamily s F r C ∧
      ∀ (j : ℕ) (a : Chow.Group X), Chow.IsEffective a → Chow.IsEffective (C j a) :=
  lem_effect_of_inputs fulton_chern_operators hd s hX F r hF hgen

/-- Lemma 4.4: the multiplicities of the canonical rate product decrease in each index. -/
theorem lem_eta {n : ℕ} (_hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    (∀ p p' k, 1 ≤ p → p ≤ p' → p' < n → 1 ≤ k → k < n →
      etaExponent w p' k ≤ etaExponent w p k) ∧
    (∀ p k k', 1 ≤ p → p < n → 1 ≤ k → k ≤ k' → k' < n →
      etaExponent w p k' ≤ etaExponent w p k) := by
  obtain ⟨hp, hk⟩ := eta_monotonicity w
  constructor
  · intro p p' k h₁ h₂ _ _ _
    exact hp k h₁ (h₁.trans h₂) h₂
  · intro p k k' _ _ h₁ h₂ _
    exact hk p h₁ (h₁.trans h₂) h₂

end TasepSchubert
