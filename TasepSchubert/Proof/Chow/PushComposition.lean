/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import TasepSchubert.Attr
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Order.KrullDimension
import Mathlib.Topology.Inseparable
import Mathlib.Topology.LocallyFinsupp.Pushforward

/-!
# Composing the cycle pushforwards in the tower

A dimension drop at either stage remains a drop in the composite. In equal dimensions the
coefficients instead multiply by the tower law for residue fields. Applying these facts to the
point masses of a cycle identifies the composite with the required proper pushforward.
-/

public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Function.locallyFinsuppWithin

universe u

/-- Every specialization chain ending at the image point lifts backwards along a closed map;
its length is therefore bounded by the height of the source point. -/
theorem height_image_le_of_closed {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (x : X) : Order.height (f x) ≤ Order.height x := by
  apply Order.height_le
  intro p hp
  induction p using RelSeries.inductionOn' generalizing x with
  | singleton y => simp
  | snoc p y hy ih =>
    rw [RelSeries.last_snoc] at hp
    have hlt : p.last < f x := hp ▸ hy
    obtain ⟨a, hxa, ha⟩ := hf.specializingMap (Scheme.le_iff_specializes.mp hlt.le)
    have hax : a < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxa) fun e => by
      apply hlt.not_ge
      rw [← ha]
      exact f.base.hom.map_specializes (Scheme.le_iff_specializes.mp e)
    rw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left (ih a ha.symm) _).trans (Order.height_add_one_le hax)

/-- The degree at a point in a composite morphism is the product of the two residue degrees,
including the convention of zero degree for an infinite extension. -/
theorem residueDegree_comp {X Y S : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ S) (x : X) :
    (p ≫ q).residueDegree x = p.residueDegree x * q.residueDegree (p x) := by
  let A := S.residueField (q (p x))
  let B := Y.residueField (p x)
  let C := X.residueField x
  let : Algebra A B := (q.residueFieldMap (p x)).hom.toAlgebra
  let : Algebra B C := (p.residueFieldMap x).hom.toAlgebra
  let : Algebra A C := ((q.residueFieldMap (p x) ≫ p.residueFieldMap x).hom).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  unfold Scheme.Hom.residueDegree
  rw [Scheme.residueFieldMap_comp, Nat.mul_comm]
  exact (Module.finrank_mul_finrank A B C).symm

/-- For consecutive closed maps, the product of the two multiplicities in the cycle map is
the multiplicity in the composite. -/
theorem mapCoeff_comp {X Y S : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ S)
    (hp : IsClosedMap p) (hq : IsClosedMap q) (x : X) :
    AlgebraicCycle.mapCoeff (p ≫ q) Order.height Order.height x =
      AlgebraicCycle.mapCoeff p Order.height Order.height x *
      AlgebraicCycle.mapCoeff q Order.height Order.height (p x) := by
  have h₁ := height_image_le_of_closed p hp x
  have h₂ := height_image_le_of_closed q hq (p x)
  simp only [AlgebraicCycle.mapCoeff, residueDegree_comp, Scheme.Hom.comp_apply]
  by_cases h : Order.height x = Order.height (p x)
  · simp only [h, ite_true]
    split_ifs <;> simp
  · have h' : Order.height x ≠ Order.height (q (p x)) :=
      fun he => h (le_antisymm (he ▸ h₂) h₁)
    simp [h, h']

/-- Pushing a point mass gives a point mass at its image with the cycle-map multiplicity. -/
theorem map_single_cycle {X Y : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p]
    [DecidableEq X] [DecidableEq Y] (x : X) (a : ℤ) :
    AlgebraicCycle.map p Order.height Order.height (single x a) =
      single (p x) (a * (AlgebraicCycle.mapCoeff p Order.height Order.height x : ℤ)) := by
  classical
  ext y
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, single_apply]
  rw [finsum_eq_single _ x]
  · by_cases h : y = p x
    · simp [h]
    · simp [h, Ne.symm h]
  · intro z hzx
    simp [hzx]

/-- The push of a cycle is the sum of its individually pushed point masses. Multiple
points with the same image contribute to the same coefficient. -/
theorem map_cycle_eq_sum {X Y : Scheme.{u}} [CompactSpace X] (p : X ⟶ Y) [QuasiCompact p]
    [DecidableEq Y] (D : AlgebraicCycle X ℤ) :
    D.map p Order.height Order.height = ∑ x ∈ D.finite_support.toFinset,
      single (p x) (D x * (AlgebraicCycle.mapCoeff p Order.height Order.height x : ℤ)) := by
  classical
  ext y
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, coe_sum, Finset.sum_apply,
    single_apply]
  rw [finsum_mem_def]
  rw [finsum_eq_finsetSum_of_support_subset (s := D.finite_support.toFinset)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p x = y
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, Ne.symm hx]
  · intro x hx
    change x ∈ D.finite_support.toFinset
    apply D.finite_support.mem_toFinset.mpr
    intro hz
    apply hx
    change D x = 0 at hz
    simp [Set.indicator, hz]

/-- Proper pushforwards for consecutive steps compose to the proper pushforward required
by the assertion about the entire tower. -/
@[tasep_schubert "lem_geometry_comp_push"]
theorem IsProperPushforwardOperator.comp {K : Type u} [Field K] {X Y S : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] [IsNoetherian S] (s : S ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType s] {p : X ⟶ Y} {q : Y ⟶ S} [IsProper p] [IsProper q]
    {f : Group X →+ Group Y} {g : Group Y →+ Group S}
    (hg : IsProperPushforwardOperator s q g) (hf : IsProperPushforwardOperator (q ≫ s) p f) :
    IsProperPushforwardOperator s (p ≫ q) (g.comp f) := by
  classical
  intro D
  rw [AddMonoidHom.comp_apply, hf D, map_cycle_eq_sum p D, map_sum, map_sum,
    map_cycle_eq_sum (p ≫ q) D, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hg, map_single_cycle, mapCoeff_comp p q p.isClosedMap q.isClosedMap,
    Nat.cast_mul, mul_assoc]
  rfl

end TasepSchubert.Chow
