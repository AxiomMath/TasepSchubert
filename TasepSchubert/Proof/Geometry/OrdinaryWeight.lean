/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.FlagWeightPair
public import TasepSchubert.Proof.Geometry.TwoFlagResidue
import TasepSchubert.Proof.LogConcavity.SteadyRotation
import TasepSchubert.Proof.LogConcavity.Rotation
import TasepSchubert.Proof.Maximality
import TasepSchubert.Proof.StationaryProperties

/-!
# Ordinary product-Schubert positivity

Use one sufficiently large product of complete flag varieties for the reduced weight and
for the full weight. Cyclic symmetry lets us compute the residue at a word starting with
one, and maximality of the removed factor is the Kim–Williams argument from Section 3.
-/

public section

namespace TasepSchubert

open TasepSchubert.Geometry FlagInputs Chow AffineGeometry

/-- Lift the geometric positivity of each residue and its diagram multiple from words
beginning with one to all cyclic shifts, preserving the canonical rate factor. -/
theorem ordinary_weights_of_positive_residues (hkw : KimWilliamsMonomial) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (hpos : ∀ v : Equiv.Perm (Fin n), v ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      let P := matrixBasisToWeightPoly
        (matrixResidue (extractionData v) (Birational.canonical_valid hn v))
      SchubertProductPositive n P ∧ SchubertProductPositive n (eta v * P))
    (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, ψ w = eta w * F ∧
      (∀ a ∈ schubertRatePairs n, ¬jumpRate a.1 a.2 ∣ F) ∧
      ∀ f ∈ [F, ψ w], SchubertProductPositive n f := by
  obtain ⟨k, hk⟩ := LogConcavity.exists_shift_startsWithOne hn w
  let v := (finRotate n ^ k).trans w
  let P := matrixResidue (extractionData v) (Birational.canonical_valid hn v)
  have hposv := hpos v hk
  have heq : ψ v = eta v * matrixBasisToWeightPoly P :=
    weight_eq_eta_mul_matrixResidue hn ψ hψ v hk
  have hz : ψ (Equiv.refl _) ≠ 0 := by
    rw [hψ.identity_eq_eta]
    intro h
    exact specializeUZero_eta_ne_zero (Equiv.refl (Fin n)) (by rw [h, map_zero])
  have hw : ψ v = ψ w := LogConcavity.steady_shift hψ hz w k
  have he : ψ w = eta w * matrixBasisToWeightPoly P :=
    hw.symm.trans (heq.trans
      (congrArg (· * matrixBasisToWeightPoly P) (LogConcavity.eta_shift w k)))
  refine ⟨_, he, ?_, ?_⟩
  · rintro ⟨p, l⟩ ha
    obtain ⟨hp, hl, hpl⟩ := mem_schubertRatePairs.mp ha
    exact no_rate_dvd_quotient hkw hn ψ hψ w _ he hp hl hpl
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hposv.1
    · rw [← hw, heq]
      exact hposv.2

end TasepSchubert
