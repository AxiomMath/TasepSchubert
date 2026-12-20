/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.OrdinaryWeight
import TasepSchubert.Proof.Geometry.FlagResiduePositive
import TasepSchubert.Proof.Geometry.DiagramEffective
import TasepSchubert.Proof.Geometry.FlagModels
import TasepSchubert.Proof.Geometry.FlagWeightPair

/-!
# Theorem 2.1

Take a sufficiently large pair of complete flags. The reduced weight is the pushforward
of the incidence dual's top Chern class. For the full weight, apply the top Chern operators
of the generated diagram duals to that effective class before lifting to polynomials.
-/

public section

namespace TasepSchubert

open TasepSchubert.Geometry AffineGeometry

/-- Theorem 2.1, with the maximality statement: both the reduced and the unreduced
steady weight are positive in the product of the two ordinary Schubert bases. -/
theorem thm_main_ordinary_of_inputs (hkw : KimWilliamsMonomial)
    (hd : ChernDegeneracyInput.{0}) (hflag : FlagPositivityInput)
    {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, ψ w = eta w * F ∧
      (∀ a ∈ schubertRatePairs n, ¬jumpRate a.1 a.2 ∣ F) ∧
      ∀ f ∈ [F, ψ w], SchubertProductPositive n f := by
  apply ordinary_weights_of_positive_residues hkw hn ψ hψ _ w
  intro v _
  let A := extractionData v
  have hA := Birational.canonical_valid hn v
  let P := matrixResidue A hA
  let N := n + max (n.choose 3) (max P.totalDegree ((finiteEta v * P).totalDegree))
  let M := twoFlagModel hflag N
  obtain ⟨c, hc⟩ := exists_tautologicalAction M
  have hr : n - 1 ≤ N := by dsimp [N]; omega
  have he := flagResidue_effective hd hn hr A hA M c hc
  exact positive_pair_of_flag_classes hflag M c hc v P (by dsimp [N]; omega) hr
    (flagRootFamily_commute_of_tautological M c hc) he
    (flagWeightEval_eta_effective hkw hd hn hr v M c hc he)

end TasepSchubert
