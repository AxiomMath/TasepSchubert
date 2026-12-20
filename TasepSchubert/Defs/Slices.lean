/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Logic.Equiv.Defs
public import TasepSchubert.Defs.Schubert
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions

/-!
# Finite variables, Schubert slices, and marked-vacancy evaluation

The finite alphabets for a system of size `n` are indexed by `Fin (n - 1)`, with
paper subscript `i.val + 1`. Sites are indexed independently by `Fin s`, also with
paper subscript `c.val + 1`. We use injective variable substitutions from the finite
rings into the shared polynomial rings. A finite presentation is an equality after
this substitution, so any term with an out-of-range subscript prevents that equality.
-/

@[expose] public section

namespace TasepSchubert

open MvPolynomial
open scoped BigOperators

/-- The finite variable set of a polynomial in `x`, `u`, and `s` sites. -/
abbrev WeightSiteVars (n s : ℕ) := (Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin s

/-- The finite variable set after extracting a Schubert coefficient in `x`. -/
abbrev SchubertSliceVars (n s : ℕ) := Fin (n - 1) ⊕ Fin s

/-- Insert a finite-site polynomial with the literal `x` and `u` subscripts in its coefficients. -/
noncomputable def embedSitePolynomial {n s : ℕ} :
    MvPolynomial (WeightSiteVars n s) ℤ →ₐ[ℤ] SitePoly s :=
  aeval (Sum.elim (Sum.elim (fun i => C (xVar (i.val + 1)))
    (fun i => C (uVar (i.val + 1)))) X)

/-- Insert a slice in the shared polynomial ring, without introducing any `x` variables. -/
noncomputable def embedSchubertSlice {n s : ℕ} :
    MvPolynomial (SchubertSliceVars n s) ℤ →ₐ[ℤ] SitePoly s :=
  aeval (Sum.elim (fun i => C (uVar (i.val + 1))) X)

/-- Specialize `u = 0` in the site polynomial, leaving the site variables unchanged. -/
noncomputable def specializeSiteUZero {s : ℕ} : SitePoly s →+* SitePoly s :=
  MvPolynomial.map specializeUZero

/-- Specialize `u = 0` in a Schubert slice, keeping only the site variables. -/
noncomputable def specializeSliceUZero {n s : ℕ} :
    MvPolynomial (SchubertSliceVars n s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) ℤ :=
  aeval (Sum.elim (fun _ => 0) X)

/-- An expansion in `𝔖_σ(x)` with coefficients in `u` and the site variables.
Use `s = 0` for ordinary weights, and the `ω` site variables for homogenized weights. -/
def IsSchubertSiteExpansion {n s N : ℕ} (f : SitePoly s)
    (a : Equiv.Perm (Fin N) → MvPolynomial (SchubertSliceVars n s) ℤ) : Prop :=
  f = ∑ σ, C (schubertX σ) * embedSchubertSlice (a σ)

/-- Substitute `x = x₀`, `u = 0`, and `t_c = θ_c t` in a finite site polynomial. -/
noncomputable def evaluateMarkPolynomial {n s : ℕ} (x₀ : Fin (n - 1) → ℝ)
    (θ : Fin s → ℝ) :
    MvPolynomial (WeightSiteVars n s) ℤ →+* Polynomial ℝ :=
  eval₂Hom (Int.castRingHom (Polynomial ℝ))
    (Sum.elim (Sum.elim (fun i => Polynomial.C (x₀ i)) (fun _ => 0))
      (fun c => Polynomial.C (θ c) * Polynomial.X))

end TasepSchubert
