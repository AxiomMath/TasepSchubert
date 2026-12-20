/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.IncidenceBundle
public import TasepSchubert.Proof.Geometry.IncidenceChern
public import TasepSchubert.Proof.Chow.ProjectiveLineBundle
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# The top Chern operator of the incidence sum

The sheaf sum of Section 4.4, with its actual inclusion maps, provides the exact sequences
to which Whitney is applied. Thus the formula also works on a relative tower with
nonsplit input flags.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Tower Bridge
open Stacks.SheafOfModules.Tensor (sheafTensor)
open Stacks.Chow (fieldChowSituation)

universe u

variable {Y : Scheme.{u}} {X V : Y.Modules} {r m : ℕ}

/-- Filtration of the sheaf sum for an arbitrary decreasing profile. Its quotient at `j`
is the tensor of the specified prefix of the first flag with the named line of the second. -/
def incidenceSumFiltration (U : BundleFlag X r) (W : BundleFlag V m) (hX : IsVectorBundle X)
    (k : Fin m → Fin (r + 1)) (hk : Antitone k) (L : Fin m → Y.Modules)
    (hL : IsLineQuotientFamily W L) : IncidenceChernFiltration
      (fun j => Scheme.Modules.tensorObj (U.obj (k j)) (L j)) (fun j => (k j).val) := by
  refine IncidenceChernFiltration.ofCokernels (fun i => (incidenceSum U W hX k i : Y.Modules))
    ?_ (fun j => hasRank_tensor_line (U.rank _) (bundleFlag_line_step W hL j).1)
    (incidenceSumInclusion U W hX k) (fun _ => inferInstanceAs (Mono (Subobject.ofLE _ _ _))) ?_
  · rw [incidenceSum_zero]
    exact Chow.hasRank_zero_of_isZero ((isZero_zero _).of_iso Subobject.botCoeIsoZero)
  · intro j
    let a := (hL j).choose
    have ha := (hL j).choose_spec.1
    let e := (hL j).choose_spec.2.some
    let b := (W.nested j.castSucc j.succ j.castSucc_le_succ).choose
    have := W.mono j.succ
    have hb : b = a := (cancel_mono (W.incl j.succ)).mp
      ((W.nested _ _ j.castSucc_le_succ).choose_spec.trans ha.symm)
    let d := (incidenceSumQuotient U W hX k hk j).some
    let l : cokernel b ≅ L j := cokernelIsoOfEq hb ≪≫ e
    exact d ≪≫ ((sheafTensor Y.sheaf).obj (U.obj (k j))).mapIso l

/-- The class `B` in Section 4.4 is the dual top Chern operator of the actual sheaf sum.
Only its root interpretation is prescribed; no intersection, rank or Whitney identities
for this particular sheaf are assumed. -/
theorem incidenceSum_dualTopChern_eq_B {n : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    {K : Type u} [Field K] [IsNoetherian Y]
    (s : Y ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
    (U : BundleFlag X (n - 1)) (W : BundleFlag V m) (hX : IsVectorBundle X)
    (M : Fin (n - 1) → Y.Modules) (hM : IsLineQuotientFamily U M)
    (L : Fin m → Y.Modules) (hL : IsLineQuotientFamily W L)
    (φ : MovePolynomial m →+* AddMonoid.End (Chow.Group Y))
    (hx : ∀ p, letI := invertible_of_hasRank (bundleFlag_line_step U hM p).1
      φ (MvPolynomial.C (xVar (p.val + 1))) = -firstChernTotal (fieldChowSituation K) s (M p))
    (hz : ∀ j, letI := invertible_of_hasRank (bundleFlag_line_step W hL j).1
      φ (MvPolynomial.X j) = -firstChernTotal (fieldChowSituation K) s (L j)) :
    let F := incidenceSumFiltration U W hX (incidenceRankIndex A) (incidenceRankIndex_antitone A hA)
      L hL
    dualTopChern s (incidenceSum U W hX (incidenceRankIndex A) (Fin.last m) : Y.Modules)
      (F.rank (Fin.last m)) (F.hasRank _) = φ (B n A.b) :=
  incidence_dualTopChern_eq_B s A.b φ (.ofBundleFlag U M hM) (.ofBundleFlag W L hL) hx hz _

end TasepSchubert.Geometry
