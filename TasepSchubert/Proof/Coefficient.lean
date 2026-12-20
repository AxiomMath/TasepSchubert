/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Proof.Specialization

/-!
# The steady formula from the spectral formula

This implication is polynomial algebra once the normalized spectral extension exists.
-/

public section

namespace TasepSchubert

/-- Specialize a supplied full formula. The additional premise is the existence of a spectral
family extending the given stationary solution. -/
theorem prop_formula_of_full (hex : CantiniExchange) (hfull : ∀ {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩),
    let ms := canonicalMoves w
    (G w : SiteSeries n) = MvPowerSeries.C (eta w) *
      spectralRhs w (fun j : Fin ms.length ↦ (ms.get j).r) (fun j ↦ (ms.get j).h)) :
    ∀ {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly) (_hψ : IsSteadyState ψ)
        (w : Equiv.Perm (Fin n)) (_hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩),
        let ms := canonicalMoves w
        let r : Fin ms.length → ℕ := fun j ↦ (ms.get j).r
        let b := residueBounds n r
        ∃ F : WeightPoly, ψ w = eta w * F ∧ F = formulaRhs n r ∧
          specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) := by
  intro n hn ψ hψ w hw
  obtain ⟨G, hG⟩ := hex hn ψ hψ
  let ms := canonicalMoves w
  exact formula_of_spectralRhs w (fun j : Fin ms.length ↦ (ms.get j).r)
    (fun j ↦ (ms.get j).h) (G w) (ψ w) (eta w) (hG.constant w) (hfull hn ψ hψ G hG w hw)

end TasepSchubert
