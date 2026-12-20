/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.FlagPolynomialLift
public import TasepSchubert.Proof.LogConcavity.RateLines

/-!
# Lifting the pair of effective classes

The equation `ψ = η F` holds already in the polynomial ring. On a sufficiently large pair
of flags, the same coordinate bound therefore lifts the two effective classes to polynomial
Schubert expansions.
-/

public section

namespace TasepSchubert.Geometry

open AlgebraicGeometry Chow FlagInputs MvPolynomial AffineGeometry

/-- The final polynomial-lifting step with both weights tested on the same flag pair. -/
theorem positive_pair_of_flag_classes (h : FlagPositivityInput) {n N : ℕ}
    (M : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group M.X))
    (ht : IsTautologicalAction M c) (w : Equiv.Perm (Fin n))
    (P : MvPolynomial (MatrixBasis n) ℤ) (hN : n + max P.totalDegree
      ((finiteEta w * P).totalDegree) ≤ N)
    (hr : n - 1 ≤ N) (comm : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j))
    (he : IsEffective (commutingEval (flagPrefixRoots hr c) (flagPrefixRoots_commute hr c comm) P
      (fundamental M.X)))
    (hmul : IsEffective (flagWeightEval c comm (eta w)
      (commutingEval (flagPrefixRoots hr c) (flagPrefixRoots_commute hr c comm) P
        (fundamental M.X)))) :
    SchubertProductPositive n (matrixBasisToWeightPoly P) ∧
      SchubertProductPositive n (eta w * matrixBasisToWeightPoly P) := by
  let v := commutingEval (flagPrefixRoots hr c) (flagPrefixRoots_commute hr c comm)
  have hη : v (finiteEta w) = flagWeightEval c comm (eta w) := by
    rw [← matrixBasisToWeightPoly_finiteEta w, flagWeightEval_matrixBasisToWeightPoly hr]
  have hfull : IsEffective (v (finiteEta w * P) (fundamental M.X)) := by
    rw [map_mul, hη]
    exact hmul
  have hpos := (flagProductExpansion_of_matrixEval_effective h M c ht comm hr
    (finiteEta w * P) (by omega) hfull).2
  rw [map_mul, matrixBasisToWeightPoly_finiteEta] at hpos
  exact ⟨(flagProductExpansion_of_matrixEval_effective h M c ht comm hr P (by omega) he).2,
    hpos⟩

end TasepSchubert.Geometry
