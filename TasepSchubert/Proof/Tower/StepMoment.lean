/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.Indices
public import TasepSchubert.Proof.Tower.Segre

/-!
# The residue for a single step of the extraction schedule

The relative dimension determined by the flag construction is exactly the threshold of
the coefficient formula. This is a polynomial identity; identifying its roots with
commuting Chern operators on the relative flag scheme is a separate geometric step.
-/

public section

namespace TasepSchubert.Tower

/-- The single-column residue vanishes below fiber dimension and otherwise extracts the
indicated coefficient of the ratio in equation (4.3), with the complete homogeneous
series giving the inverse of the base Chern polynomial. -/
theorem tower_step_moment {R : Type*} [CommRing R] {n m : ℕ}
    (A : ExtractionData n m) (hm : Monotone A.b) (j : Fin m)
    (u : Fin (A.b j + 1) → R) (z : Fin m → R) (a : ℕ) :
    residueUnivariate (A.b j) u
        (Polynomial.X ^ a * ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C (z i))) =
      if A.b j - A.d j ≤ a then
        PowerSeries.coeff (a - (A.b j - A.d j))
          ((∏ i ∈ A.I j, chernFactor (z i)) * completeSeries u)
      else 0 := by
  rw [residue_incoming_differences, shiftedCoeff]
  change (if A.b j ≤ a + A.d j then _ else 0) = _
  have h := incoming_le_width A hm j
  by_cases ha : A.b j - A.d j ≤ a
  · rw [ite_eq_left ha, ite_eq_left (by omega : A.b j ≤ a + A.d j)]
    rw [show a + (A.I j).card - A.b j = a - (A.b j - A.d j) by
      change a + A.d j - A.b j = _
      omega]
  · rw [ite_eq_right ha, ite_eq_right (by omega : ¬ A.b j ≤ a + A.d j)]

end TasepSchubert.Tower
