/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.IncidenceAmbient
public import TasepSchubert.Proof.Geometry.TwoFlagResidue
import TasepSchubert.Proof.Chow.ProjectiveLineBundle

/-!
# Effectivity of the reduced two-alphabet weight

The two coefficient bundles embed in the two rank-`N` trivial bundles. Their pullbacks,
shifted copies and tensor products give the required global generation on the tower.
-/

public section

namespace TasepSchubert.Geometry

open Chow Tower Bridge FlagInputs AlgebraicGeometry CategoryTheory

/-- Equation (answer) gives an effective class for the finite residue of every valid schedule. -/
theorem flagResidue_effective (hd : ChernDegeneracyInput.{0}) {n m N : ℕ}
    (hn : 3 ≤ n) (hr : n - 1 ≤ N) (A : ExtractionData n m) (hA : A.Valid)
    (F : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X))
    (hc : IsTautologicalAction F c) : IsEffective (commutingEval (flagPrefixRoots hr c)
      (flagPrefixRoots_commute hr c (flagRootFamily_commute_of_tautological F c hc))
      (matrixResidue A hA) (fundamental F.X)) := by
  apply flagResidue_effective_of_incidenceGeneration hd hn hr A hA F c hc
  intro Y p W hT
  let k : Fin (N + 1) := ⟨n - 1, Nat.lt_succ_of_le hr⟩
  have := (F.flag false).mono k
  have := (F.flag true).mono k
  let e := SheafOfModules.pullbackObjFreeIso F.s.toRingCatSheafHom (Fin N)
  exact globallyGenerated_relativeIncidenceSum_dual A hA p (initialSubflag (F.flag false) hr) W
    ((F.flag false).rank k).isVectorBundle ((F.flag true).rank k).isVectorBundle
    ((F.flag false).incl k) ((F.flag true).incl k)
    ((F.flag false).quotientBundle k) ((F.flag true).quotientBundle k) e e (Fin.last m)

/-- The reduced weight is product-Schubert positive: take the product of the Stacks towers
in sufficiently large rank and lift its effective residue class to a polynomial. -/
theorem residue_schubertProductPositive (hd : ChernDegeneracyInput.{0}) (h : FlagPositivityInput)
    {n m : ℕ} (hn : 3 ≤ n) (A : ExtractionData n m) (hA : A.Valid) :
    SchubertProductPositive n (AffineGeometry.matrixBasisToWeightPoly (matrixResidue A hA)) := by
  let N := n + (matrixResidue A hA).totalDegree
  let M := twoFlagModel h N
  obtain ⟨c, hc⟩ := exists_tautologicalAction M
  have hr : n - 1 ≤ N := by dsimp [N]; omega
  exact schubertProductPositive_of_matrixEval_effective h M c hc hr _ le_rfl
    (flagResidue_effective hd hn hr A hA M c hc)

end TasepSchubert.Geometry
