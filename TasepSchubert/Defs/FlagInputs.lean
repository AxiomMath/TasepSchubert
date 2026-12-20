/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Basic.Complex.Basic
public import TasepSchubert.Defs.Chow
public import TasepSchubert.Defs.Schubert
public import TasepSchubert.Definitions

/-!
# External flag-variety inputs

A model of a product of complete flags represents tuples of flags of subbundles of the trivial
complex bundle. Polynomial evaluation applies the specified tautological dual Chern operators
to the fundamental class in integral Chow homology; no independent coefficient ring is chosen.
The geometric results are stated as propositions, not assumed as axioms.
-/

@[expose] public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow

open FlagInputs

namespace FlagInputs

/-- Inclusion of the first `j` standard coordinate lines of the trivial bundle. -/
noncomputable def coordinateInclusion {N : ℕ} (j : Fin (N + 1)) :
    trivial j.val ⟶ trivial N :=
  SheafOfModules.freeMap (Fin.castLE (Nat.le_of_lt_succ j.isLt))

open Scheme.Modules in
/-- At a complex point, the intersection of the tautological rank-`i` subspace with the first
`j` standard coordinate lines has dimension at least the northwest rank of `σ`.
These are the ordinary Schubert conditions with dimension `ℓ(σ)`, not the opposite locus. -/
def IsSchubertPoint {N : ℕ} (F : Model Unit N) (σ : Equiv.Perm (Fin N))
    (t : Point ⟶ F.X) (h : t ≫ F.s = 𝟙 Point) : Prop :=
  ∀ i j : Fin (N + 1),
    let k := (Finset.univ.filter fun a : Fin N => a.val < i.val ∧ (σ a).val < j.val).card
    let a := (pullback t).map ((F.flag ()).incl i) ≫ (pullbackComp t F.s).hom.app _ ≫
      (pullbackCongr h).hom.app _ ≫ (pullbackId Point).hom.app _
    ∃ r ≥ k, HasRank (Limits.pullback a (coordinateInclusion j)) r

end FlagInputs

/-- Schubert slicing (Brion; the argument in §4.3 and Corollary 7.2). The integral closed
subscheme is pinned down by the ordinary Schubert rank conditions on complex points.
Integration on it extracts the Schubert coefficient, also usable coefficientwise when other
polynomial variables are present. -/
@[tasep_schubert "thm_ext_schubert_slicing"]
def SchubertSlicingInput : Prop :=
  ∀ {N : ℕ} (F : Model Unit N) (L : Fin N → F.X.Modules),
    IsLineQuotientFamily (F.flag ()) L → ∀ σ : Equiv.Perm (Fin N),
    ∃ (Z : Scheme) (_ : IsNoetherian Z) (_ : IsIntegral Z) (i : Z ⟶ F.X)
      (_ : IsClosedImmersion i) (_ : IsProper (i ≫ F.s))
      (c : Fin N → AddMonoid.End (Chow.Group Z)) (push : Chow.Group Z →+ Chow.Group Point),
      (∀ (t : Point ⟶ F.X) (h : t ≫ F.s = 𝟙 Point),
        (∃ a : Point ⟶ Z, a ≫ i = t) ↔ IsSchubertPoint F σ t h) ∧
      (∀ j, IsFirstChernOperator ((Scheme.Modules.pullback i).obj (L j)) (-c j)) ∧
      IsProperPushforwardOperator (𝟙 Point) (i ≫ F.s) push ∧
      ∀ b : Equiv.Perm (Fin N) → ℤ,
        push (evalOnFundamental c (fun _ => 0) (∑ τ, b τ • schubertX τ)) =
          b σ • fundamental Point

end TasepSchubert
