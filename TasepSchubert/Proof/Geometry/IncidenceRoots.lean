/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.IncidenceTopClass
public import TasepSchubert.Proof.Chow.CommutingEvaluation
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Evaluation of the incidence class in its geometric roots

The row and tower lines have commuting divisor operators. They therefore give an actual
evaluation of the move polynomial, without any choice of splitting or of a Chow ring
multiplication. Row indices in `B` start at one; bundle quotients in Lean start at zero.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge MvPolynomial
open Stacks.Chow (fieldChowSituation)

universe u

variable {Y : Scheme.{u}} [IsNoetherian Y] {K : Type u} [Field K]
  (s : Y ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]

/-- Evaluate integer polynomials at the dual first Chern operators of a family of lines. -/
def dualRootEval {ι : Type*} (L : ι → Y.Modules) (hL : ∀ i, HasRank (L i) 1) :
    MvPolynomial ι ℤ →+* AddMonoid.End (Chow.Group Y) :=
  letI (i : ι) := invertible_of_hasRank (hL i)
  letI (i : ι) := (hasRank_iff _ 1).mp (hL i)
  commutingEval (fun i => -firstChernTotal (fieldChowSituation K) s (L i))
    (fun i j => lineRoots_commute K s (L i) (L j))

/-- The operator for a single root is minus the first Chern operator of the original line. -/
theorem dualRootEval_X {ι : Type*} (L : ι → Y.Modules) (hL : ∀ i, HasRank (L i) 1) (i : ι) :
    letI := invertible_of_hasRank (hL i)
    dualRootEval s L hL (X i) = -firstChernTotal (fieldChowSituation K) s (L i) := by
  simp [dualRootEval]

/-- Embed the row and move variables into a common polynomial ring; variables not used by
`B` are killed. -/
def rowMoveCoordinates (r m : ℕ) : MovePolynomial m →+* MvPolynomial (Fin r ⊕ Fin m) ℤ :=
  let row (p : ℕ) : MvPolynomial (Fin r ⊕ Fin m) ℤ :=
    if h : p - 1 < r ∧ 0 < p then X (.inl ⟨p - 1, h.1⟩) else 0
  eval₂Hom (eval₂Hom C (Sum.elim row (fun _ => 0))) (fun j => X (.inr j))

/-- Evaluation at the two actual flags. -/
def incidenceRootEval {r m : ℕ} (M : Fin r → Y.Modules) (L : Fin m → Y.Modules)
    (hM : ∀ i, HasRank (M i) 1) (hL : ∀ j, HasRank (L j) 1) :
    MovePolynomial m →+* AddMonoid.End (Chow.Group Y) :=
  (dualRootEval s (Sum.elim M L) (fun i => Sum.recOn i hM hL)).comp (rowMoveCoordinates r m)

/-- The canonical evaluation of `B` is `c_top(A*)` for the embedded sheaf sum. -/
theorem incidenceSum_topClass {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    {T V : Y.Modules} (U : BundleFlag T (n - 1)) (W : BundleFlag V m) (hT : IsVectorBundle T)
    (M : Fin (n - 1) → Y.Modules) (hM : IsLineQuotientFamily U M)
    (L : Fin m → Y.Modules) (hL : IsLineQuotientFamily W L) :
    let F := incidenceSumFiltration U W hT (incidenceRankIndex A) (incidenceRankIndex_antitone A hA)
      L hL
    dualTopChern s (incidenceSum U W hT (incidenceRankIndex A) (Fin.last m) : Y.Modules)
      (F.rank (Fin.last m)) (F.hasRank _) =
      incidenceRootEval s M L (fun i => (bundleFlag_line_step U hM i).1)
        (fun j => (bundleFlag_line_step W hL j).1) (B n A.b) := by
  apply incidenceSum_dualTopChern_eq_B A hA s U W hT M hM L hL
  · intro p
    simp only [incidenceRootEval, rowMoveCoordinates, RingHom.comp_apply, eval₂Hom_C, xVar,
      eval₂Hom_X', Sum.elim_inl, Nat.add_sub_cancel, p.isLt, Nat.zero_lt_succ, and_self,
      dite_true]
    exact dualRootEval_X s _ _ (Sum.inl p)
  · intro j
    simp only [incidenceRootEval, rowMoveCoordinates, RingHom.comp_apply, eval₂Hom_X']
    exact dualRootEval_X s _ _ (Sum.inr j)

end TasepSchubert.Geometry
