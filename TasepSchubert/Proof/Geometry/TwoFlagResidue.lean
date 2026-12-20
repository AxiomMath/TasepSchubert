/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.EffectiveIncidence
public import TasepSchubert.Proof.Geometry.FlagPolynomialLift
import TasepSchubert.Proof.Geometry.FlagIncidenceTower
import TasepSchubert.Proof.Chow.ProjectiveLineBundle

/-!
# Realizing the reduced weight on the flag pair

Both base alphabets are evaluated on the tautological flags. The tower over the second
one computes the finite residue class in the base, with the first flag pulled up to supply
the row factors. This isolates the use of global generation from the class computation.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge FlagInputs MvPolynomial AffineGeometry
open Scheme.Modules (pullback)
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)

/-- Section 4.4, equations (push) and (answer), followed by effectivity. The generation
check here is for the specific flags on the tower, not for a polynomial representation. -/
theorem flagResidue_effective_of_incidenceGeneration (hd : ChernDegeneracyInput.{0})
    {n m N : ℕ} (hn : 3 ≤ n) (hr : n - 1 ≤ N) (A : ExtractionData n m) (hA : A.Valid)
    (F : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X))
    (hc : IsTautologicalAction F c)
    (hgen : ∀ (Y : Scheme) (p : Y ⟶ F.X)
      (W : BundleFlag
        ((pullback p).obj (shiftBundle ((F.flag true).obj ⟨n - 1, by omega⟩) m)) m)
      (hT : IsVectorBundle ((pullback p).obj ((F.flag false).obj ⟨n - 1, by omega⟩))),
      IsGloballyGenerated (dualSheaf (incidenceSum
        ((initialSubflag (F.flag false) hr).baseChange p (Iso.refl _)) W hT
        (incidenceRankIndex A) (Fin.last m) : Y.Modules))) :
    IsEffective (commutingEval (flagPrefixRoots hr c)
      (flagPrefixRoots_commute hr c (flagRootFamily_commute_of_tautological F c hc))
      (matrixResidue A hA) (fundamental F.X)) := by
  let v := commutingEval (flagPrefixRoots hr c)
    (flagPrefixRoots_commute hr c (flagRootFamily_commute_of_tautological F c hc))
  have hv (i : MatrixBasis n) : v (X i) = flagPrefixRoots hr c i := commutingEval_X ..
  have := F.smooth
  obtain ⟨Y, hY, p, hp, W, L, z, pull, push, _, _, hl, hz, hf, hs, hm⟩ :=
    twoFlag_incidence_tower hn A hA hr F c hc
  obtain ⟨M, hM, hcM⟩ := hc
  let U := initialSubflag (F.flag false) hr
  let k : Fin (N + 1) := ⟨n - 1, Nat.lt_succ_of_le hr⟩
  have hb := ((F.flag false).rank k).pullback p |>.isVectorBundle
  apply matrixResidue_effective_of_generated hd A hA F.s p U W hb _
    (initialSubflag_lines _ _ (hM false)) L hl v z _ hz pull push hf hs _ (hgen Y p W hb)
  · intro i
    rw [hv]
    exact hcM false (i.castLE hr)
  · simp only [hv]
    exact hm

end TasepSchubert.Geometry
