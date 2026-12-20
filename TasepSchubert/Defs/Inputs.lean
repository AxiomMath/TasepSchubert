/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions

/-!
# External stationary and spectral inputs

These are propositions, not axioms. Proofs conditional on a cited result take the relevant
proposition as an explicit hypothesis.
-/

@[expose] public section

namespace TasepSchubert

/-- Cantini's normalized stationary solution exists in the *integer polynomial ring* and
is unique there. See Cantini, Sections 2–3, with the paper's signs and normalization. -/
@[tasep_schubert "thm_ext_steady"]
def CantiniStationarity : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃! ψ : Equiv.Perm (Fin n) → WeightPoly, IsSteadyState ψ

/-- Existence of the normalized spectral family in the `t` coordinates. This includes the
exchange system of Cantini, *Inhomogenous Multispecies TASEP on a ring with spectral
parameters*, (23), (27), (28), (34), with the normalization of Kim–Williams, *Schubert
Polynomials, the Inhomogeneous TASEP, and Evil-Avoiding Permutations*, IMRN (2023), Prop. 4.2.
The word rotates right when the site arguments rotate left (see also KW Example 4.4). -/
@[tasep_schubert "thm_ext_exchange"]
def CantiniExchange : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ ψ : Equiv.Perm (Fin n) → WeightPoly, IsSteadyState ψ →
    ∃ G, IsSpectralFamily ψ G

end TasepSchubert
