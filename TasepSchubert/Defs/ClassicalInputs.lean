/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Data.Fintype.Perm
public import TasepSchubert.Attr
public import TasepSchubert.Defs.CombinatorialInputs
public import TasepSchubert.Defs.Queues
public import TasepSchubert.Defs.Schubert
public import TasepSchubert.Defs.Slices
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions

/-!
# Schubert basis and multiline queue inputs

The truth of these propositions is not built into the polynomials or queue algorithms.
-/

@[expose] public section

namespace TasepSchubert

open MvPolynomial

/-- Ordinary Schubert basis theorem, in the finite stages of the stable polynomial ring. -/
@[tasep_schubert "thm_ext_schubert_basis"]
def StableSchubertBasisInput : Prop :=
  ∀ f : WeightPoly, (∀ i ∈ f.vars, ∃ p : ℕ, i = Sum.inl (p + 1)) →
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃! c : Equiv.Perm (Fin N) → ℤ, f = ∑ σ, c σ • schubertX σ

/-- Kim–Williams, Definition 9.1 and Theorem 9.3, at zero second alphabet and with site
exponents reversed. Every summand uses the actual rightward search in its queue. -/
@[tasep_schubert "thm_ext_queue_formula"]
def MarkedQueueInput : Prop :=
  ∀ {m : ℕ}, 3 ≤ m + 1 → ∀ (ψ : Equiv.Perm (Fin (m + 1)) → WeightPoly)
    (G : Equiv.Perm (Fin (m + 1)) → SitePoly (m + 1)),
    IsSteadyState ψ → IsSpectralFamily ψ G → ∀ w,
      specializeSiteUZero (G w) = MultilineQueue.generatingFunction w
        (fun p => C (xVar p)) (queueSiteVariable (n := m + 1))

end TasepSchubert
