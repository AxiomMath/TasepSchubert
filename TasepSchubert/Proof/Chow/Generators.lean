/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyFinsupp

/-!
# Testing Chow operators on integral subvarieties

Every point is the generic point of its reduced closure. Splitting a cycle into point masses
therefore reduces agreement on Chow homology to agreement on integral closed generators.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Function.locallyFinsuppWithin

universe u

/-- The reduced closure of a point gives an integral closed subscheme with that generic point. -/
theorem exists_closed_generic {X : Scheme.{u}} (x : X) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (_ : IsIntegral Z) (_ : IsClosedImmersion i),
      i (genericPoint Z) = x := by
  let V : TopologicalSpace.Closeds X := ⟨closure {x}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  have hV : (I.support : Set X) = closure {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal V
  have : IsReduced I.subscheme := by
    apply (IsReduced.iff_of_openCover I.subscheme I.subschemeCover.openCover).2
    intro U
    let W : X.affineOpens := U
    change IsReduced (Spec (CommRingCat.of (Γ(X, W.val) ⧸ I.ideal W)))
    have : _root_.IsReduced (Γ(X, W.val) ⧸ I.ideal W) := by
      apply (Ideal.isRadical_iff_quotient_reduced _).mp
      change ((Scheme.IdealSheafData.vanishingIdeal V).ideal W).IsRadical
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    infer_instance
  have hI : IsIrreducible (I.support : Set X) := hV ▸ isIrreducible_singleton.closure
  have : IrreducibleSpace I.subscheme := Subtype.irreducibleSpace hI
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced I.subscheme
  have hx : x ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι, hV]
    exact subset_closure (Set.mem_singleton x)
  obtain ⟨y, hy⟩ := hx
  have hg : IsGenericPoint y Set.univ := by
    rw [isGenericPoint_def,
      I.subschemeι.isClosedEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton, hy, ← hV, ← I.range_subschemeι, Set.preimage_range]
  exact ⟨I.subscheme, I.subschemeι, inferInstance, inferInstance,
    (congrArg I.subschemeι ((genericPoint_spec I.subscheme).eq hg)).trans hy⟩

/-- Decompose an integral cycle as the sum of its integer multiplicities on point generators. -/
theorem cycle_eq_sum_single {X : Scheme.{u}} [CompactSpace X] [DecidableEq X]
    (D : AlgebraicCycle X ℤ) :
    D = ∑ x ∈ D.finite_support.toFinset, D x • (single x 1 : AlgebraicCycle X ℤ) := by
  classical
  calc
    D = ∑ x ∈ D.finite_support.toFinset, single x (D x) :=
      (sum_apply_smul_single_eq_self_on_univ D.finite_support).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
      ext y
      change (single x (D x) : AlgebraicCycle X ℤ) y =
        (↑(D x • single x (1 : ℤ)) : X → ℤ) y
      by_cases h : y = x <;> simp [coe_zsmul, single_apply, h]

/-- Two additive maps out of Chow homology are equal if they agree on the classes of all
integral closed subschemes. -/
theorem hom_ext_subvarieties {X : Scheme.{u}} [IsNoetherian X] {A : Type*} [AddCommGroup A]
    {f g : Group X →+ A} (h : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsIntegral Z]
      [IsClosedImmersion i], f (subvarietyClass i) = g (subvarietyClass i)) : f = g := by
  classical
  apply AddMonoidHom.ext
  intro a
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective (rationalEquivalences X) a
  change f (cycleClass D) = g (cycleClass D)
  nth_rw 1 2 [cycle_eq_sum_single D]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨Z, i, hZ, hi, hx⟩ := exists_closed_generic x
  have hxi : subvarietyClass i = cycleClass (single x 1) := by rw [subvarietyClass, hx]
  rw [← hxi, h i]

end TasepSchubert.Chow
