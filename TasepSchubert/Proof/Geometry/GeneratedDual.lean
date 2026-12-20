/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import StacksFrontier.AlgebraicGeometry.Modules.DualFreeFinite
import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import TasepSchubert.Bridge.ProjectiveLines

/-!
# Globally generated duals of subbundles

The global linear forms on a trivial ambient bundle restrict to generators of the dual of
any subbundle. This applies to the incidence and diagram bundles of Section 4.4 without
choosing a global splitting of the subbundle.
-/

public section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Bridge
open Stacks.AlgebraicGeometry.ReflexiveModules

universe u

/-- Restriction of linear forms to a subbundle is an epimorphism. -/
theorem epi_dualMap_of_subbundle {X : Scheme.{u}} {A V : X.Modules} (i : A ⟶ V) [Mono i]
    (hA : IsVectorBundle A) (hV : IsVectorBundle V) (hQ : IsVectorBundle (cokernel i)) :
    Epi (dualMap i) := by
  exact epi_dualMap_of_shortExact i (cokernel.π i) (cokernel.condition i) inferInstance
    inferInstance (ShortComplex.exact_cokernel i)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree
      (hM := (isVectorBundle_iff _).mp hA) A)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree
      (hM := (isVectorBundle_iff _).mp hV) V)
    (Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree
      (hM := (isVectorBundle_iff _).mp hQ) (cokernel i))

/-- A subbundle in a trivial finite-rank ambient bundle has globally generated dual. -/
theorem globallyGenerated_dual_of_trivial_ambient {X : Scheme.{u}} {A V : X.Modules}
    (i : A ⟶ V) [Mono i] (hA : IsVectorBundle A) (hV : IsVectorBundle V)
    (hQ : IsVectorBundle (cokernel i)) {I : Type u} [Finite I]
    (e : V ≅ SheafOfModules.free I) : IsGloballyGenerated (dualSheaf A) := by
  let d : SheafOfModules.free I ≅ dualSheaf V :=
    (dualSheafFreeIso X I).symm ≪≫ dualSheafIsoOfIso e
  let G : (dualSheaf V).GeneratingSections :=
    (SheafOfModules.GeneratingSections.equivOfIso d) (SheafOfModules.free.generatingSections I)
  exact ⟨@SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _ G (dualMap i)
    (epi_dualMap_of_subbundle i hA hV hQ)⟩

end TasepSchubert.Geometry
