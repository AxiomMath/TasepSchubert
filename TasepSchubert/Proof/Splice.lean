/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Residue
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Factors in a single insertion

`frame` carries the site factors that change as the last particle crosses the fixed prefix;
`outside` is common to the whole crossing. Old move indices are unchanged by insertion.
-/

@[expose] public noncomputable section

namespace TasepSchubert.SpectralProof

open scoped BigOperators

/-- Append one column or label to a tuple. -/
abbrev snoc {α : Type*} {m : ℕ} (t : Fin m → α) (a : α) : Fin (m + 1) → α :=
  Fin.snoc t a

/-- The indices contributing a difference factor at the new column. -/
def active {m : ℕ} (n : ℕ) (t : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => m ≤ i.val + (n - 1 - t i)

/-- Linear numerators released by rotating the shorter rows. -/
def sprouts {m : ℕ} (n : ℕ) (t : Fin m → ℕ) : Polynomial (MovePolynomial m) :=
  ∏ i ∈ active n t, (1 - Polynomial.C (MvPolynomial.X i) * Polynomial.X)

/-- The univariate polynomial entering the chain of divided differences. -/
def seed {m : ℕ} (n : ℕ) (t : Fin m → ℕ) : Polynomial (MovePolynomial m) :=
  (P (n - 1 - (active n t).card)).map MvPolynomial.C * sprouts n t

/-- The factors of the old integrand retained after extending all old geometric rows. -/
def carry {m : ℕ} (n : ℕ) (t : Fin m → ℕ) : MvPowerSeries (Fin n) (MovePolynomial m) :=
  let a := ExtractionData.ofTypes n t
  MvPowerSeries.C (D a.b * B n a.b) * ∏ i, H (min n (a.L i + 1)) (MvPolynomial.X i)

/-- The particle and crossed-label factors after the first `k` of `r` adjacent swaps. -/
def frame {n : ℕ} (r k : ℕ) (h : Fin n) : SitePoly n :=
  ∏ c : Fin n, atSite c (if c.val < k then P c.val * Q n (h.val + 1)
    else if c.val = k then P k else if c.val ≤ r then P (c.val - 1) else 1)

/-- The unchanged outside factor, symmetric on the working prefix. -/
def outside {m n : ℕ} (v : Equiv.Perm (Fin n)) (t : Fin m → ℕ) (hs : Fin m → Fin n)
    (r : ℕ) : SitePoly n :=
  ∏ c : Fin n, atSite c (if c.val ≤ r then Qw hs else
    let i : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
    P ((ExtractionData.ofTypes n t).p i) * Qwc v hs i)

/-- Promote a scalar site polynomial to one allowing old move variables. -/
abbrev promote {m n : ℕ} : SitePoly n →+* MvPolynomial (Fin n) (MovePolynomial m) :=
  MvPolynomial.map (MvPolynomial.C : WeightPoly →+* MovePolynomial m)

/-- Interpret the final univariate variable as the last move variable. -/
def joinLast {m : ℕ} : Polynomial (MovePolynomial m) →+* MovePolynomial (m + 1) :=
  Polynomial.eval₂RingHom (MvPolynomial.rename Fin.castSucc).toRingHom
    (MvPolynomial.X (Fin.last m))

end TasepSchubert.SpectralProof
