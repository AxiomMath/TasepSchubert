/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Spectral
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Equiv.Defs

/-!
# Notation for cited combinatorial inputs

The auxiliary definitions below express the fixed-point inclusions, Lehmer codes, staircase
bounds, and substitution of the site variables in the marked-queue formula of the paper.
This module does not assume any of the cited results.
-/

@[expose] public section

open scoped BigOperators

namespace TasepSchubert

/-- Include `S_N` in `S_(N+1)` by appending a fixed point at the end of the word. -/
def schubertAppendFixed {N : ℕ} (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) :=
  finSuccEquivLast.symm.permCongr σ.optionCongr

/-- The Lehmer code counts the smaller entries strictly to the right of each position. -/
def schubertLehmerCode {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin N => p < j ∧ σ j < σ p).card

/-- The number of inversions of the word, obtained by summing the entries of its Lehmer code. -/
def schubertInversionCount {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ p : Fin N, schubertLehmerCode σ p

/-- Every monomial uses only positive `x` subscripts and has `x_i` exponent at most `N - i`.
In particular, neither the `u` alphabet nor `x_0` is used. -/
def IsSchubertStaircase (N : ℕ) (f : WeightPoly) : Prop :=
  ∀ d ∈ f.support, ∀ v, d v ≤ v.elim (fun i => if i = 0 then 0 else N - i) (fun _ => 0)

/-- The site variable with paper column subscript `c`, or zero outside `1, …, n`.
`MultilineQueue.generatingWeight` only supplies in-range column subscripts. -/
noncomputable def queueSiteVariable {n : ℕ} (c : ℕ) : SitePoly n :=
  if h : 0 < c ∧ c ≤ n then MvPolynomial.X ⟨c - 1, by omega⟩ else 0

end TasepSchubert
