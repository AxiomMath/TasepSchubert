/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Order.KrullDimension
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
public import TasepSchubert.Defs.Chow

/-!
# The dimension function of the Stacks library over a field

Over `fieldChowSituation k` the relative dimension of a point is the transcendence degree of its
residue field. On a scheme locally of finite type over `k` it equals the order height of the
point, which is the dimension used in `TasepSchubert.Defs.Chow`.
-/

@[expose] public section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- The value of a dimension function vanishing at a specialization `z` of `x` is at most the
height of `x`. -/
theorem toNat_le_height {Z : Scheme.{u}} (d : DimensionFunction Z) (hd : ∀ x, 0 ≤ d x)
    {z : Z} (hz : d z = 0) :
    ∀ (n : ℕ) (x : Z), x ⤳ z → (d x).toNat = n → (n : ℕ∞) ≤ Order.height x := by
  intro n
  induction n with
  | zero => intro x _ _; simp
  | succ n ih =>
    intro x hxz hn
    have hne : x ≠ z := by
      rintro rfl
      simp [hz] at hn
    obtain ⟨y, himm, hyz⟩ := d.exists_isImmediateSpecialization hxz hne
    have hstep := d.step_immediate himm
    have hy := hd y
    have hlt : y < x := lt_iff_le_not_ge.mpr
      ⟨himm.1, fun h => himm.2.1 (Specializes.antisymm himm.1 h).eq⟩
    have := ih y hyz (by omega)
    push_cast
    exact (add_le_add this le_rfl).trans (Order.height_add_one_le hlt)

/-- A nonnegative dimension function which vanishes at a specialization of `x` computes the
height of `x`. -/
theorem height_eq_toNat {Z : Scheme.{u}} (d : DimensionFunction Z) (hd : ∀ x, 0 ≤ d x)
    {x z : Z} (hxz : x ⤳ z) (hz : d z = 0) :
    Order.height x = ((d x).toNat : ℕ∞) := by
  refine le_antisymm ?_ (toNat_le_height d hd hz _ x hxz rfl)
  have hmono : StrictMono fun y : Z => (d y).toNat := by
    intro a b hab
    have hspec : b ⤳ a := hab.le
    have := d.strictAnti_specializes hspec hab.ne'
    have := hd a
    change (d a).toNat < (d b).toNat
    omega
  simpa using Order.height_le_height_apply_of_strictMono _ hmono x

variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ (Stacks.Chow.fieldChowSituation k).S)
  [LocallyOfFiniteType s]

/-- The relative dimension over a field is nonnegative. -/
theorem relativeDimension_nonneg (x : X) :
    0 ≤ Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction s x :=
  haveI : JacobsonSpace (Stacks.Chow.fieldChowSituation k).S :=
    inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of k)))
  Stacks.Chow.relativeDimension_nonneg _ (fun _ _ => rfl) s x

/-- Over a field, the Stacks relative dimension is the order height of the point. -/
theorem height_eq_relativeDimension (x : X) :
    Order.height x = ((Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction s x).toNat : ℕ∞) := by
  have : JacobsonSpace (Stacks.Chow.fieldChowSituation k).S :=
    inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of k)))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨z, hz, hzclosed⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set X))
    ⟨x, subset_closure (Set.mem_singleton x)⟩ isClosed_closure.isLocallyClosed
  obtain ⟨d, hd⟩ := Stacks.Chow.relativeDimension_isDimensionFunction
    (Stacks.Chow.fieldChowSituation k).isUniversallyCatenary
    (Stacks.Chow.fieldChowSituation k).dimensionFunction s
  rw [← hd x]
  refine height_eq_toNat d (fun y => by rw [hd]; exact relativeDimension_nonneg k s y)
    (specializes_iff_mem_closure.mpr hz) ?_
  rw [hd]
  exact Stacks.Chow.relativeDimension_eq_zero_of_isClosed _ (fun _ _ => rfl) s z hzclosed

/-- Height `n` is the same as relative dimension `n`. -/
theorem height_eq_natCast_iff (x : X) (n : ℕ) :
    Order.height x = n ↔ Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction s x = n := by
  rw [height_eq_relativeDimension k s, Nat.cast_inj]
  have := relativeDimension_nonneg k s x
  omega

/-- Pushforward of cycles with height weights is pushforward with the Stacks weights. -/
theorem map_height_eq_map_relativeDimension {Y : Scheme.{u}}
    (t : Y ⟶ (Stacks.Chow.fieldChowSituation k).S) [LocallyOfFiniteType t]
    (f : X ⟶ Y) [QuasiCompact f] (c : AlgebraicCycle X ℤ) :
    c.map f Order.height Order.height =
      c.map f
        (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction s)
        (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction t) := by
  have h (x : X) : Order.height x = Order.height (f x) ↔
      Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction s x =
        Stacks.Chow.relativeDimension
          (Stacks.Chow.fieldChowSituation k).dimensionFunction t (f x) := by
    rw [height_eq_relativeDimension k s, height_eq_relativeDimension k t, Nat.cast_inj]
    have := relativeDimension_nonneg k s x
    have := relativeDimension_nonneg k t (f x)
    omega
  apply Function.locallyFinsuppWithin.ext
  intro y
  simp only [AlgebraicCycle.map, AlgebraicCycle.mapCoeff, Function.locallyFinsupp.map_apply, h]

end TasepSchubert.Bridge
