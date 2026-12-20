/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernWhitney.GradedCapRing
public import TasepSchubert.Bridge.VectorBundlePullback

/-!
# Graded cap families on the total Chow group

Read each coefficient of a Stacks graded cap family as an endomorphism of the project's
total Chow group. Convolution then becomes the usual coefficientwise product of series of
endomorphisms; the degree transports in the graded formula disappear.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (ChowSituation chowGroup GradedCapFamily)
open scoped DirectSum

universe u

variable (C : ChowSituation.{u}) {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S)
  [LocallyOfFiniteType s]

/-- Coefficient `j` of a graded cap family, acting on total Chow homology. -/
def gradedCapTotal (A : GradedCapFamily (chowGroup C s)) (j : ℕ) :
    AddMonoid.End (Chow.Group X) :=
  (DirectSum.toAddMonoid fun k : ℤ => (ofChowGroup C s (k - j)).comp (A k j)).comp
    (directSumChowGroupEquiv C s).symm.toAddMonoidHom

/-- A homogeneous input is sent to the image of the corresponding graded cap product. -/
theorem gradedCapTotal_ofChowGroup (A : GradedCapFamily (chowGroup C s)) (j : ℕ) (k : ℤ)
    (a : chowGroup C s k) :
    gradedCapTotal C s A j (ofChowGroup C s k a) = ofChowGroup C s (k - j) (A k j a) := by
  classical
  have h : (directSumChowGroupEquiv C s).symm (ofChowGroup C s k a) =
      DirectSum.of (chowGroup C s) k a := by
    rw [AddEquiv.symm_apply_eq]
    exact (DirectSum.toAddMonoid_of _ _ _).symm
  change DirectSum.toAddMonoid _ ((directSumChowGroupEquiv C s).symm _) = _
  rw [h, DirectSum.toAddMonoid_of]
  rfl

/-- Degree transport has no effect after inclusion into total Chow homology. -/
theorem ofChowGroup_gradedDegreeCast {k l : ℤ} (h : k = l) (a : chowGroup C s k) :
    ofChowGroup C s l (Stacks.Chow.gradedDegreeCast (chowGroup C s) h a) =
      ofChowGroup C s k a := by
  subst h
  rfl

/-- A convolution coefficient acts as a sum of compositions of the coefficient operators. -/
theorem gradedCapTotal_mul (A B : GradedCapFamily (chowGroup C s)) (m : ℕ) :
    gradedCapTotal C s (A * B) m =
      ∑ j ∈ Finset.range (m + 1), gradedCapTotal C s A (m - j) * gradedCapTotal C s B j := by
  ext a
  induction a using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof k a =>
    have sum_apply (f : ℕ → AddMonoid.End (Chow.Group X)) (v : Chow.Group X) :
        (∑ j ∈ Finset.range (m + 1), f j) v = ∑ j ∈ Finset.range (m + 1), f j v :=
      AddMonoidHom.finsetSum_apply _ _ _
    rw [gradedCapTotal_ofChowGroup, sum_apply]
    change ofChowGroup C s _ (Stacks.Chow.convolve A B k m a) = _
    rw [Stacks.Chow.convolve_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Stacks.Chow.convolveTerm_of_le _ _ _ (Finset.mem_range_succ_iff.mp hj)]
    change ofChowGroup C s _ (Stacks.Chow.gradedDegreeCast _ _ _) =
      gradedCapTotal C s A _ (gradedCapTotal C s B _ (ofChowGroup C s _ _))
    rw [ofChowGroup_gradedDegreeCast, gradedCapTotal_ofChowGroup, gradedCapTotal_ofChowGroup]

end TasepSchubert.Bridge
