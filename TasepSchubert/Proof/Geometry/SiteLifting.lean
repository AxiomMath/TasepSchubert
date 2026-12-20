/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.ClassicalInputs
public import TasepSchubert.Proof.Geometry.SiteResidue
public import TasepSchubert.Proof.Geometry.FlagPolynomialLift
import TasepSchubert.Proof.Degeneration.Expansion
import TasepSchubert.Proof.LogConcavity.Rotation
import TasepSchubert.Proof.Tower.Prefix

/-!
# Lifting a site coefficient on the one-flag model

Once the reduced coefficient is effective, the one-flag basis lifts it. Restoring the
canonical factor multiplies by products of prefix Schubert polynomials. Finally the
simultaneous rotation of the word and the sites aligns the selected coefficient.
-/

public section

namespace TasepSchubert.Geometry

open AlgebraicGeometry Chow FlagInputs MvPolynomial

/-- The one-flag root action, extended by the zero second alphabet, is the ordered
polynomial action used for the coefficient in Section 6.1. -/
theorem schubertPositive_of_oneFlag_siteClass (h : FlagPositivityInput) {n N : ℕ}
    (M : Model Unit N) (c : Unit → Fin N → AddMonoid.End (Chow.Group M.X))
    (hc : IsTautologicalAction M c) (p : WeightPoly) (hv : UsesOnlyX n p)
    (hN : n + p.totalDegree ≤ N)
    (x : Bool → Fin N → AddMonoid.End (Chow.Group M.X)) (hx : x false = c ())
    (hu : x true = fun _ => 0) (comm : ∀ i j, Commute (flagRootFamily x i) (flagRootFamily x j))
    (he : IsEffective (flagWeightEval x comm p (fundamental M.X))) : SchubertPositive p := by
  apply (h.2.2.1 M c hc p hv hN _).2
  rw [← hx, ← hu, evalOnFundamental_eq_flagWeightEval x comm]
  exact he

/-- The final two steps of the proof of Theorem 2.5, given the Schubert positivity of the
one-flag residue at each site degree for each word starting with `1`. -/
theorem spectral_positive_of_siteResidues (hmul : SchubertProductInput) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (hsite : ∀ v : Equiv.Perm (Fin n), v ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      ∀ d : Fin n →₀ ℕ, let A := extractionData v
        SchubertPositive (specializeUZero (residue A.b (D A.b * siteTowerPolynomial A d))))
    (w : Equiv.Perm (Fin n)) (γ : Fin n →₀ ℕ) :
    ∃ F : WeightPoly, specializeUZero ((G w).coeff γ) = specializeUZero (eta w) * F ∧
      SchubertPositive (specializeUZero ((G w).coeff γ)) ∧ SchubertPositive F := by
  obtain ⟨k, hk⟩ := LogConcavity.exists_shift_startsWithOne hn w
  let r := finRotate n ^ k
  let v := r.trans w
  let d := Finsupp.mapDomain r.symm γ
  obtain hd : Finsupp.mapDomain r d = γ := by
    rw [show Finsupp.mapDomain r d = Finsupp.mapDomain (r ∘ r.symm) γ from
      Finsupp.mapDomain_comp (f := r.symm) (g := r) (v := γ) |>.symm]
    simp
  have hcoeff : (G w).coeff γ = (G v).coeff d := by
    rw [spectral_rotate_pow hG w k, ← hd]
    exact coeff_rename_mapDomain r r.injective (G v) d
  have heq := specialize_spectralWeight_coeff hn ψ hψ G hG v hk d
  rw [LogConcavity.eta_shift w k] at heq
  rw [hcoeff, heq]
  have hq := hsite v hk d
  exact ⟨_, rfl, Tower.specializeUZero_eta_mul_positive hmul w hq, hq⟩

end TasepSchubert.Geometry
