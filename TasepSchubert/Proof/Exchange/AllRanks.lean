/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
import TasepSchubert.Attr
import TasepSchubert.Proof.Exchange.Normalization
import TasepSchubert.Proof.Exchange.ScatteringFixed
import TasepSchubert.Proof.Exchange.StationaryUnique
import TasepSchubert.Proof.Exchange.SpecializedSweep
import TasepSchubert.Proof.SpectralFormula

/-!
# Cantini's exchange system and the steady coefficient formula

The rational circuit fixed vector satisfies the local exchanges and rotation. Rescaling by
its identity entry and applying integral descent gives the normalized spectral extension.
-/

public section

namespace TasepSchubert

/-- Scattering and integral descent produce both a normalized polynomial stationary family
and a spectral family extending it. -/
theorem exists_steady_and_spectral {n : ℕ} (hn : 3 ≤ n) :
    ∃ ψ G, IsSteadyState (n := n) ψ ∧ IsSpectralFamily ψ G := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨F, hF, hp, he, hu⟩ := Exchange.exists_scattering_fixed m
      obtain ⟨hex, hrot⟩ := Exchange.exchange_of_scatteringOp F hF hp hu
      exact Exchange.steady_and_spectral_of_rational hn F hex hrot he

/-- Cantini's normalized stationary polynomial family exists and is unique. -/
@[tasep_schubert "thm_stationary_exists_unique"]
theorem cantiniStationarity : CantiniStationarity := by
  intro n hn
  obtain ⟨ψ, _, hψ, _⟩ := exists_steady_and_spectral hn
  exact ⟨ψ, hψ, fun _ hφ => IsSteadyState.unique hφ hψ⟩

/-- Every normalized polynomial stationary family has the prescribed spectral extension. -/
@[tasep_schubert "thm_exchange_spectral_extension"]
theorem cantiniExchange : CantiniExchange := by
  intro n hn ψ hψ
  obtain ⟨φ, G, hφ, hG⟩ := exists_steady_and_spectral hn
  exact ⟨G, hφ.unique hψ ▸ hG⟩

/-- Proposition 3.1: the stationary coefficient formula without an exchange premise. -/
@[tasep_schubert "prop_exchange_steady_residue"]
theorem prop_formula : ∀ {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (_hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) (_hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩),
    let ms := canonicalMoves w
    let r : Fin ms.length → ℕ := fun j ↦ (ms.get j).r
    let b := residueBounds n r
    ∃ F : WeightPoly, ψ w = eta w * F ∧ F = formulaRhs n r ∧
      specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) :=
  prop_formula_of_exchange cantiniExchange

end TasepSchubert
