/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Main

/-! # Satisfying the formal challenge -/

@[expose] public section

namespace TasepSchubert.Challenge

/-- **`thm_main` — Theorem 2.1.** The canonical rate product is the largest product of jump
rates dividing the weight, and both the weight and its quotient by that product are positive in
the product of the two ordinary Schubert bases, given the Kim–Williams maximal monomial theorem,
Fulton's class of a degeneracy scheme, and positivity of effective classes on flag varieties. -/
theorem thm_main (hkw : KimWilliamsMonomial) (hd : ChernDegeneracyInput.{0})
    (hflag : FlagPositivityInput) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, ψ w = eta w * F ∧
      (∀ a ∈ schubertRatePairs n, ¬jumpRate a.1 a.2 ∣ F) ∧
      ∀ f ∈ [F, ψ w], SchubertProductPositive n f :=
  thm_main_ordinary_of_inputs hkw hd hflag hn ψ hψ w

/-- **`cor_lw` — Corollary 2.2.** Schubert positivity before and after removing the largest
monomial, given the inputs of Theorem 2.1 and nonnegativity of the coefficients of Schubert
polynomials. -/
theorem cor_lw (hkw : KimWilliamsMonomial) (hd : ChernDegeneracyInput.{0})
    (hflag : FlagPositivityInput)
    (hcoeff : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : (ℕ ⊕ ℕ) →₀ ℕ),
      0 ≤ (schubertX σ).coeff d)
    {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * F ∧
      (∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ F) ∧
      SchubertPositive (specializeUZero (ψ w)) ∧ SchubertPositive F :=
  cor_lw_of_inputs hkw hd hflag hcoeff hn ψ hψ w

/-- **`thm_marks` — Theorem 2.5.** After setting the second alphabet to zero, Schubert
positivity holds with all site exponents fixed, also after removing the specialized rate
factor, given Fulton's class of a degeneracy scheme, positivity of effective classes on flag
varieties, and nonnegativity of Schubert structure constants. -/
theorem thm_marks (hd : ChernDegeneracyInput.{0}) (hflag : FlagPositivityInput)
    (hmul : SchubertProductInput) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (γ : Fin n →₀ ℕ) :
    ∃ F : WeightPoly, specializeUZero ((G w).coeff γ) = specializeUZero (eta w) * F ∧
      SchubertPositive (specializeUZero ((G w).coeff γ)) ∧ SchubertPositive F :=
  thm_marks_of_inputs hd hflag hmul hn ψ hψ G hG w γ

/-- **`prop_formula` — Proposition 3.1.** The polynomial residue formula and its one-alphabet
coefficient formula. -/
theorem prop_formula {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    let ms := canonicalMoves w
    let r : Fin ms.length → ℕ := fun j ↦ (ms.get j).r
    let b := residueBounds n r
    ∃ F : WeightPoly, ψ w = eta w * F ∧ F = formulaRhs n r ∧
      specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) :=
  TasepSchubert.prop_formula hn ψ hψ w hw

/-- **`prop_full` — Proposition 3.3.** The full spectral identity, with only the polynomial rate
denominator cleared. -/
theorem prop_full {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    let ms := canonicalMoves w
    (G w : SiteSeries n) = MvPowerSeries.C (eta w) *
      spectralRhs w (fun j : Fin ms.length ↦ (ms.get j).r) (fun j ↦ (ms.get j).h) :=
  TasepSchubert.prop_full hn ψ hψ G hG w hw

/-- **`lem_dd` — Lemma 3.4.** Weighted divided differences equal the residue of the reflected
polynomial against the geometric series. -/
theorem lem_dd {A : Type*} [CommRing A] {n : ℕ} (r : Fin n) (hr : 1 ≤ r.val)
    (hrn : r.val + 2 ≤ n) (a : ℕ → A) (f : Polynomial A) (hf : f.natDegree ≤ n - 1) :
    (chainDD r.val (chainInput r a f) : MvPowerSeries (Fin n) A) =
      (chainDenominator r a : MvPowerSeries (Fin n) A) * ddRhs n r.val a f :=
  TasepSchubert.lem_dd r hr hrn a f hf

section IntersectionTheory

open AlgebraicGeometry CategoryTheory Chow

/-- **`lem_tower` — Lemma 4.2.** The relative incidence flags form a projective bundle tower
with successive dimensions `b_j - d_j`, and its proper pushforward is the stated residue. -/
theorem lem_tower {n m : ℕ} (hn : 3 ≤ n) (A : ExtractionData n m) (hA : A.Valid)
    {S : Scheme} [IsNoetherian S] (s : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] [IsSeparated s]
    {E : S.Modules} (F : BundleFlag E (n - 1)) (hF : IsIso (F.incl (Fin.last (n - 1)))) :
    ∃ (Y : Scheme) (_ : IsNoetherian Y) (p : Y ⟶ S) (_ : IsProper p)
      (W : BundleFlag ((Scheme.Modules.pullback p).obj (shiftBundle E m)) m)
      (L : Fin m → Y.Modules) (M : Fin (n - 1) → S.Modules)
      (c : Fin m → AddMonoid.End (Chow.Group Y))
      (u : Fin (n - 1) → AddMonoid.End (Chow.Group S))
      (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S),
      IsIncidenceFlagScheme A hA F p W ∧
      IsProjectiveTower p (List.ofFn fun j => A.b j - A.d j) ∧
      IsLineQuotientFamily W L ∧ IsLineQuotientFamily F M ∧
      (∀ j, IsFirstChernOperator (L j) (c j)) ∧
      (∀ k, IsFirstChernOperator (M k) (u k)) ∧
      IsIntegralPreimagePullback p pull ∧ IsProperPushforwardOperator s p push ∧
      ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
        push (g.sum fun a ξ => (orderedPowers (fun j => -c j) a) (pull ξ)) =
          g.sum fun a ξ => evalOperators (fun k => -u k) (towerResidue A hA a) ξ :=
  TasepSchubert.lem_tower hn A hA s F hF

/-- **`lem_effect` — Lemma 4.3.** Every Chern operator of a globally generated bundle preserves
the cone of effective classes on a smooth projective variety, given Fulton's class of a
degeneracy scheme. -/
theorem lem_effect (hd : ChernDegeneracyInput.{0}) {X : Scheme} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] (hX : Chow.IsProjectiveMorphism s)
    (F : X.Modules) (r : ℕ) (hF : HasRank F r) (hgen : IsGloballyGenerated F) :
    ∃ C : ℕ → AddMonoid.End (Chow.Group X), IsChernFamily s F r C ∧
      ∀ (j : ℕ) (a : Chow.Group X), IsEffective a → IsEffective (C j a) :=
  lem_effect_of_degeneracy hd s hX F r hF hgen

end IntersectionTheory

/-- **`lem_eta` — Lemma 4.4.** The multiplicities of the canonical rate product decrease in each
index. -/
theorem lem_eta {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    (∀ p p' k, 1 ≤ p → p ≤ p' → p' < n → 1 ≤ k → k < n →
      etaExponent w p' k ≤ etaExponent w p k) ∧
    (∀ p k k', 1 ≤ p → p < n → 1 ≤ k → k ≤ k' → k' < n →
      etaExponent w p k' ≤ etaExponent w p k) :=
  TasepSchubert.lem_eta hn w

end TasepSchubert.Challenge
