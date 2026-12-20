/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
import TasepSchubert.Proof.Maximality
import TasepSchubert.Proof.SpectralFormula

/-!
# Consequences at zero site degree

The existence of a spectral family is needed when only the steady weights are given. If a
spectral family is already given, its constant site coefficient recovers the steady weight
directly.
-/

public section

namespace TasepSchubert

/-- Proposition 3.1 from a normalized Cantini–Kim–Williams spectral extension. The
coefficient extraction and its specialization are the proved Section 3 computation. -/
@[tasep_schubert "prop_steady_from_exchange"]
theorem prop_formula_of_inputs (hex : CantiniExchange) : ∀ {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    (_hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩),
    let ms := canonicalMoves w
    let r : Fin ms.length → ℕ := fun j ↦ (ms.get j).r
    let b := residueBounds n r
    ∃ F : WeightPoly, ψ w = eta w * F ∧ F = formulaRhs n r ∧
      specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) :=
  prop_formula_of_exchange hex

/-- Taking zero marks gives Corollary 2.2 from Theorem 2.5 without any claim about the
constant terms of Schubert polynomials. Maximality of the monomial still uses Theorem 1.3 of
Kim and Williams. This is an implication between the two statements, not a proof of
Theorem 2.5. -/
theorem cor_lw_of_marks (hm : ∀ {n : ℕ} (_hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (_hψ : IsSteadyState ψ) (G : Equiv.Perm (Fin n) → SitePoly n) (_hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (γ : Fin n →₀ ℕ),
    ∃ F : WeightPoly, specializeUZero ((G w).coeff γ) = specializeUZero (eta w) * F ∧
      SchubertPositive (specializeUZero ((G w).coeff γ)) ∧ SchubertPositive F)
    (hex : CantiniExchange) (hkw : KimWilliamsMonomial) :
      ∀ {n : ℕ} (_hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
        (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)),
        ∃ F : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * F ∧
          (∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ F) ∧
          SchubertPositive (specializeUZero (ψ w)) ∧ SchubertPositive F := by
  intro n hn ψ hψ w
  obtain ⟨G, hG⟩ := hex hn ψ hψ
  obtain ⟨F, hF, hp, hq⟩ := hm hn ψ hψ G hG w 0
  rw [hG.constant w] at hF hp
  obtain ⟨F', hF', hmax⟩ := hkw hn ψ hψ w
  have he : F = F' := mul_left_cancel₀ (specializeUZero_eta_ne_zero w) (hF.symm.trans hF')
  exact ⟨F, hF, he ▸ hmax, hp, hq⟩

end TasepSchubert
