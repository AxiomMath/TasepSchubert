/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr
public import TasepSchubert.Definitions
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The spectral weights

The variable at a site `i : Fin n` is the paper's variable with subscript `i.val + 1`.
In the coefficient ring the natural-number indices, in contrast, are literal paper subscripts.
The exchange equation is written after clearing its two linear denominators. Neither the
stationary family nor the spectral family is selected by choice.
-/

@[expose] public section

namespace TasepSchubert

open MvPolynomial

/-- Reversal of the site exponents in the box `[0,n-1]ⁿ`, i.e. the paper's homogenization.
On a spectral weight every exponent belongs to this box. -/
noncomputable def reverseSites {n : ℕ} (f : SitePoly n) : SitePoly n :=
  ∑ e ∈ f.support, C (f.coeff e) * ∏ c : Fin n, X c ^ (n - 1 - e c)

/-- Translate every site variable by the sum of the `n - 1` variables in the second alphabet. -/
noncomputable def translateSites {n : ℕ} (f : SitePoly n) : SitePoly n :=
  eval₂ C (fun c ↦ X c + C (∑ k ∈ Finset.range (n - 1), uVar (k + 1))) f

end TasepSchubert
