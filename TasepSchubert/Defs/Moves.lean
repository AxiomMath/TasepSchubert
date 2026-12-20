/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Monotone.Defs
public import TasepSchubert.Definitions

/-!
# Move encodings of permutations

Computes the moves in Section 3 and defines the extraction data for arbitrary sequences as in
Section 4. Permutation entries, positions, and move indices are zero-based `Fin` values; a move
type `r` is the one-based type from the paper.
-/

@[expose] public section

namespace TasepSchubert

/-- The old position read at new position `i` after a move of type `r`. -/
theorem movePositions_val {n : ℕ} (r : ℕ) (i : Fin n) :
    (movePositions n r i).val =
      if i.val < r then i.val else if i.val = r then n - 1 else i.val - 1 :=
  rfl

/-- The new position of the entry previously at position `i` after a move of type `r`. -/
theorem movePositions_symm_val {n : ℕ} (r : ℕ) (i : Fin n) :
    ((movePositions n r).symm i).val =
      if i.val < r then i.val else if i.val + 1 = n then r else i.val + 1 :=
  rfl

/-- A word begins with `12⋯r` in the paper's one-based notation. -/
def FixesPrefix {n : ℕ} (r : ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i.val < r → w i = i

/-- The decreasing schedule of types for prescribed move counts. Counts outside `[1, n-2]`
do not affect the list. -/
def moveTypesFromCounts (n : ℕ) (counts : ℕ → ℕ) : List ℕ :=
  (List.range' 1 (n - 2)).reverse.flatMap fun s => List.replicate (counts s) s

/-- Execute a list of move types in order, starting from `w`. -/
def applyMoves {n : ℕ} (w : Equiv.Perm (Fin n)) (rs : List ℕ) : Equiv.Perm (Fin n) :=
  rs.foldl (fun v r => move r v) w

namespace ExtractionData

variable {n m : ℕ}

/-- Build the extraction parameters from a list of recorded moves. -/
def ofMoves (ms : List (Move n)) : ExtractionData n ms.length :=
  ofTypes n fun j => (ms.get j).r

end ExtractionData

/-- The extraction parameters for the canonical encoding of `w`. -/
def extractionData {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ExtractionData n (canonicalMoves w).length :=
  ExtractionData.ofMoves (canonicalMoves w)

end TasepSchubert
