/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.LocallyFinsupp.Pushforward
import Mathlib.Topology.Sheaves.Stalks
import TasepSchubert.Proof.Chow.Generators
import TasepSchubert.Proof.Chow.IntegralPreimages
import TasepSchubert.Proof.Chow.PullbackRank

/-!
# Rational sections and divisor first Chern operators

An affine frame of a quasicoherent line gives a frame after restriction. Local equations for
rational sections can thus be compared by the rational ratio of the sections; its principal
divisor accounts for the difference of the divisor cycles.
-/

public noncomputable section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

/-- On an affine scheme a section which freely generates global sections trivializes the
module sheaf. This uses the affine equivalence for quasicoherent modules. -/
private theorem spec_smul_restrict_bijective {R : CommRingCat.{u}} {M : (Spec R).Modules}
    [M.IsQuasicoherent] (s : Γ(M, ⊤))
    (hs : Function.Bijective (fun a : Γ(Spec R, ⊤) => a • s))
    (W : (Spec R).Opens) :
    Function.Bijective (fun a : Γ(Spec R, W) =>
      a • M.presheaf.map (homOfLE le_top : W ⟶ ⊤).op s) := by
  let O : (Spec R).Modules := SheafOfModules.unit (Spec R).ringCatSheaf
  let σ : M.sections := ⟨fun U => M.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op s,
    fun {U V} f => by
      change M.presheaf.map f (M.presheaf.map _ s) = M.presheaf.map _ s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2⟩
  let φ : O ⟶ M := M.unitHomEquiv.symm σ
  have happ (V : (Spec R).Opens) (a : Γ(Spec R, V)) :
      φ.app V a = a • M.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s := by
    have h₁ : φ.app V (1 : Γ(Spec R, V)) =
        M.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s := by
      exact congrArg (fun t : M.sections => t.val (.op V)) (M.unitHomEquiv.apply_symm_apply σ)
    have h := φ.app_smul a (1 : Γ(Spec R, V))
    change φ.app V (a * (1 : Γ(Spec R, V))) = a • φ.app V (1 : Γ(Spec R, V)) at h
    simpa only [mul_one, h₁] using h
  let G := moduleSpecΓFunctor (R := R)
  have hG : IsIso (G.map φ) := by
    apply (ConcreteCategory.isIso_iff_bijective (G.map φ)).mpr
    change Function.Bijective (fun a : Γ(Spec R, ⊤) => φ.app ⊤ a)
    have he : M.presheaf.map (homOfLE le_top : (⊤ : (Spec R).Opens) ⟶ ⊤).op s = s := by
      have hh : (homOfLE le_top : (⊤ : (Spec R).Opens) ⟶ ⊤).op = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [hh, M.presheaf.map_id, ConcreteCategory.id_apply]
    simpa only [happ, he] using hs
  have : IsIso O.fromTildeΓ := inferInstanceAs
    (IsIso (Scheme.Modules.fromTildeΓ (SheafOfModules.unit (Spec R).ringCatSheaf)))
  have hnat := (tilde.adjunction (R := R)).counit.naturality φ
  change (tilde.functor R).map (G.map φ) ≫ M.fromTildeΓ = O.fromTildeΓ ≫ φ at hnat
  have hM : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  have : IsIso φ := by
    have hφ : φ = inv O.fromTildeΓ ≫ (tilde.functor R).map (G.map φ) ≫ M.fromTildeΓ := by
      exact (IsIso.inv_hom_id_assoc _ _).symm.trans
        (congrArg (fun k => inv O.fromTildeΓ ≫ k) hnat.symm)
    rw [hφ]
    exact ((asIso O.fromTildeΓ).symm ≪≫
      (tilde.functor R).mapIso (@asIso _ _ _ _ (G.map φ) hG) ≪≫
        @asIso _ _ _ _ M.fromTildeΓ hM).isIso_hom
  have hW : Function.Bijective (fun a : Γ(Spec R, W) => φ.app W a) :=
    ConcreteCategory.bijective_of_isIso (φ.app W)
  simpa only [happ] using hW

/-- Transport a generating section and its restriction along an open immersion from an
affine scheme. The section maps and ring maps on the image opens are isomorphisms. -/
private theorem image_smul_restrict_bijective {Z : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ Z) [IsOpenImmersion f] {L : Z.Modules} [L.IsQuasicoherent]
    (s : Γ(L, f ''ᵁ ⊤)) (hs : Function.Bijective (fun a : Γ(Z, f ''ᵁ ⊤) => a • s))
    (W : (Spec R).Opens) :
    Function.Bijective (fun a : Γ(Z, f ''ᵁ W) =>
      a • L.presheaf.map (homOfLE (f.image_mono (le_top (a := W)))).op s) := by
  let M := L.restrict f
  let t : Γ(M, ⊤) := (L.restrictAppIso f ⊤).inv s
  have ht : (L.restrictAppIso f ⊤).hom t = s := by simp [t]
  have htgen : Function.Bijective (fun a : Γ(Spec R, ⊤) => a • t) := by
    convert (ConcreteCategory.bijective_of_isIso (L.restrictAppIso f ⊤).inv).comp
      (hs.comp (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv)) using 1
    ext a
    simp [t, Function.comp_def]
  let i : W ⟶ ⊤ := homOfLE le_top
  have hsec : (L.restrictAppIso f W).hom (M.presheaf.map i.op t) =
      L.presheaf.map (homOfLE (f.image_mono (le_top (a := W)))).op s := by
    rw [Scheme.Modules.map_restrictAppIso_hom_apply, ht]
  have hgen := spec_smul_restrict_bijective t htgen W
  convert (ConcreteCategory.bijective_of_isIso (L.restrictAppIso f W).hom).comp
    (hgen.comp (ConcreteCategory.bijective_of_isIso (f.appIso W).hom)) using 1
  ext a
  change _ = (L.restrictAppIso f W).hom ((f.appIso W).hom a • M.presheaf.map i.op t)
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply, hsec,
    ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]

/-- An affine basis vector remains a generator freely parametrized by scalars on every
smaller open. In particular, transitions between two affine frames are units. -/
private theorem affineFrame_restrict_bijective {Z : Scheme.{u}} {L : Z.Modules}
    [L.IsQuasicoherent] {V W : Z.Opens} (hV : IsAffineOpen V) (i : W ⟶ V)
    (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) :
    Function.Bijective (fun a : Γ(Z, W) => a • L.presheaf.map i.op (e 0)) := by
  have he : Function.Bijective (fun a : Γ(Z, V) => a • e 0) := by
    let E := e.equivFun.trans (LinearEquiv.funUnique (Fin 1) Γ(Z, V) Γ(Z, V))
    convert E.symm.bijective using 1
    ext a
    apply e.equivFun.injective
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [E, Module.Basis.equivFun_apply]
  let f := hV.fromSpec
  have htop : f ''ᵁ ⊤ = V := f.image_top_eq_opensRange.trans hV.opensRange_fromSpec
  have hW : f ''ᵁ f ⁻¹ᵁ W = W := by
    rw [f.image_preimage_eq_opensRange_inf, hV.opensRange_fromSpec, inf_eq_right.mpr (leOfHom i)]
  suffices h : ∀ (P : (Spec Γ(Z, V)).Opens) {A B : Z.Opens}, f ''ᵁ ⊤ = A →
      f ''ᵁ P = B → ∀ (j : B ⟶ A) (s : Γ(L, A)),
      Function.Bijective (fun a : Γ(Z, A) => a • s) →
      Function.Bijective (fun a : Γ(Z, B) => a • L.presheaf.map j.op s) from
    h (f ⁻¹ᵁ W) htop hW i (e 0) he
  intro P A B hA hB j s hs
  subst A; subst B
  rw [show j = homOfLE (f.image_mono (le_top (a := P))) from Subsingleton.elim _ _]
  exact image_smul_restrict_bijective f s hs P

section GenericFiber

variable {Z : Scheme.{u}} [IsIntegral Z]

/-- A nonempty open in an integral scheme contains its generic point. -/
private theorem generic_mem (U : Z.Opens) [Nonempty U] : genericPoint Z ∈ U :=
  ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

/-- The module structure on the stalk at the generic point over the function field. -/
local instance genericFiberModule (L : Z.Modules) :
    Module Z.functionField (L.presheaf.stalk (genericPoint Z)) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := Z.presheaf) L.val (genericPoint Z)

/-- The germ of a section on a nonempty open, in the generic fiber of the module. -/
private noncomputable abbrev genericGerm (L : Z.Modules) (U : Z.Opens) [Nonempty U] :
    Γ(L, U) ⟶ L.presheaf.stalk (genericPoint Z) := L.presheaf.germ U _ (generic_mem U)

/-- Restricting a section does not change its germ at the generic point. -/
private theorem genericGerm_restrict (L : Z.Modules) {U V : Z.Opens} [Nonempty U] [Nonempty V]
    (i : U ⟶ V) (s : Γ(L, V)) :
    genericGerm L U (L.presheaf.map i.op s) = genericGerm L V s :=
  L.presheaf.germ_res_apply i _ (generic_mem U) s

/-- Restricting a scalar does not change its rational function. -/
private theorem germToFunctionField_restrict {U V : Z.Opens} [Nonempty U] [Nonempty V]
    (i : U ⟶ V) (a : Γ(Z, V)) :
    Z.germToFunctionField U (Z.presheaf.map i.op a) = Z.germToFunctionField V a :=
  Z.presheaf.germ_res_apply i _ (generic_mem U) a

/-- Germs carry the multiplication of a section by a regular function to the action of its
rational function on the generic fiber. -/
private theorem genericGerm_smul (L : Z.Modules) (U : Z.Opens) [Nonempty U]
    (a : Γ(Z, U)) (s : Γ(L, U)) :
    genericGerm L U (a • s) = Z.germToFunctionField U a • genericGerm L U s :=
  PresheafOfModules.germ_smul (R := Z.presheaf) L.val (genericPoint Z) U (generic_mem U) a s

/-- The generic germ of an affine frame is nonzero and gives scalar coordinates on the
generic fiber. -/
private theorem genericFrame_bijective {L : Z.Modules} [L.IsQuasicoherent]
    {V : Z.Opens} [Nonempty V] (hV : IsAffineOpen V)
    (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) :
    Function.Bijective (fun a : Z.functionField => a • genericGerm L V (e 0)) := by
  have he : genericGerm L V (e 0) ≠ 0 := by
    intro h
    have h' : genericGerm L V (e 0) = genericGerm L V 0 := h.trans (map_zero _).symm
    obtain ⟨W, hxW, i, _, hi⟩ := L.presheaf.germ_eq (genericPoint Z)
      (generic_mem V) (generic_mem V) (e 0) 0 h'
    have : Nonempty W := ⟨⟨_, hxW⟩⟩
    exact one_ne_zero (α := Γ(Z, W)) ((affineFrame_restrict_bijective hV i e).injective
      (by simpa only [map_zero, one_smul, zero_smul] using hi))
  refine ⟨smul_left_injective _ he, fun s => ?_⟩
  obtain ⟨W, hWV, hxW, t, ht⟩ := L.presheaf.exists_le_germ_eq s (generic_mem V)
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  let i : W ⟶ V := homOfLE hWV
  obtain ⟨a, ha⟩ := (affineFrame_restrict_bijective hV i e).surjective t
  refine ⟨Z.germToFunctionField W a, ?_⟩
  change a • L.presheaf.map i.op (e 0) = t at ha
  change Z.germToFunctionField W a • genericGerm L V (e 0) = s
  rw [← genericGerm_restrict L i (e 0), ← genericGerm_smul, ha]
  exact ht

/-- A cleared equation for a rational section identifies its generic germ with the local
fraction times the germ of the chosen frame. -/
private theorem genericGerm_eq_fraction_smul {L : Z.Modules} {U V W : Z.Opens}
    [Nonempty U] [Nonempty V] [Nonempty W] (i : W ⟶ V) (j : W ⟶ U) (s : Γ(L, U))
    (e : Γ(L, V)) (a b : Γ(Z, V)) (hb : b ≠ 0)
    (h : Z.presheaf.map i.op b • L.presheaf.map j.op s =
      Z.presheaf.map i.op a • L.presheaf.map i.op e) :
    genericGerm L U s = (Z.germToFunctionField V a / Z.germToFunctionField V b) •
      genericGerm L V e := by
  have h' := congrArg (fun t => genericGerm L W t) h
  simp only [genericGerm_smul, germToFunctionField_restrict, genericGerm_restrict] at h'
  have hb' : Z.germToFunctionField V b ≠ 0 := by
    simpa only [map_zero] using (Z.germToFunctionField_injective V).ne hb
  calc
    genericGerm L U s = (Z.germToFunctionField V b)⁻¹ •
        (Z.germToFunctionField V b • genericGerm L U s) := by
      rw [← mul_smul, inv_mul_cancel₀ hb', one_smul]
    _ = (Z.germToFunctionField V a / Z.germToFunctionField V b) • genericGerm L V e := by
      rw [h', ← mul_smul, mul_comm, ← div_eq_mul_inv]

/-- Two affine frames differ on their intersection by a unit; the resulting generic factor
has order zero at every point of the intersection. -/
private theorem genericFrame_transition {L : Z.Modules} [L.IsQuasicoherent]
    {V W : Z.Opens} [Nonempty V] [Nonempty W]
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) (e' : Module.Basis (Fin 1) Γ(Z, W) Γ(L, W))
    (z : Z) (hzV : z ∈ V) (hzW : z ∈ W) [IsLocallyNoetherian Z] :
    ∃ g : Z.functionField, g ≠ 0 ∧ Z.ord g z = 0 ∧
      genericGerm L W (e' 0) = g • genericGerm L V (e 0) := by
  let T := V ⊓ W
  have hzT : z ∈ T := ⟨hzV, hzW⟩
  have : Nonempty T := ⟨⟨z, hzT⟩⟩
  let i : T ⟶ V := homOfLE inf_le_left
  let j : T ⟶ W := homOfLE inf_le_right
  obtain ⟨a, ha⟩ := (affineFrame_restrict_bijective hV i e).surjective
    (L.presheaf.map j.op (e' 0))
  obtain ⟨b, hb⟩ := (affineFrame_restrict_bijective hW j e').surjective
    (L.presheaf.map i.op (e 0))
  change a • L.presheaf.map i.op (e 0) = L.presheaf.map j.op (e' 0) at ha
  change b • L.presheaf.map j.op (e' 0) = L.presheaf.map i.op (e 0) at hb
  have hab : b * a = 1 := (affineFrame_restrict_bijective hV i e).injective (by
    rw [mul_smul, ha, hb, one_smul])
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, by rwa [mul_comm]⟩
  refine ⟨Z.germToFunctionField T a, (hu.map (Z.germToFunctionField T).hom).ne_zero,
    Z.ord_of_isUnit hu hzT, ?_⟩
  have hh := congrArg (fun t => genericGerm L T t) ha
  simpa only [genericGerm_smul, genericGerm_restrict] using hh.symm

variable [IsLocallyNoetherian Z]

/-- A local equation of a rational section expressed in an affine frame, interpreted in the
generic fiber. -/
private theorem divisorCoordinates {L : Z.Modules} {U : Z.Opens} [Nonempty U]
    (s : Γ(L, U)) (D : AlgebraicCycle Z ℤ) (z : Z)
    (h : ∃ (V : Z.Opens) (_ : Nonempty V) (_ : z ∈ V) (_ : IsAffineOpen V)
        (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) (a b : Γ(Z, V)),
      a ≠ 0 ∧ b ≠ 0 ∧
      D z = Z.ord (Z.germToFunctionField V a / Z.germToFunctionField V b) z ∧
      ∃ (W : Z.Opens) (_ : Nonempty W) (i : W ⟶ V) (j : W ⟶ U),
        Z.presheaf.map i.op b • L.presheaf.map j.op s =
          Z.presheaf.map i.op a • L.presheaf.map i.op (e 0)) :
    ∃ (V : Z.Opens) (_ : Nonempty V) (_ : z ∈ V) (_ : IsAffineOpen V)
      (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) (a : Z.functionField),
      a ≠ 0 ∧ D z = Z.ord a z ∧ genericGerm L U s = a • genericGerm L V (e 0) := by
  obtain ⟨V, hnon, hzV, hV, e, a, b, ha, hb, hD, W, hnonW, i, j, heq⟩ := h
  refine ⟨V, hnon, hzV, hV, e, _, div_ne_zero ?_ ?_, hD,
    genericGerm_eq_fraction_smul i j s (e 0) a b hb heq⟩
  · simpa only [map_zero] using (Z.germToFunctionField_injective V).ne ha
  · simpa only [map_zero] using (Z.germToFunctionField_injective V).ne hb

/-- The difference of the local orders of two sections is the order of their generic ratio.
The second section has nonzero generic germ, so this scalar is uniquely determined. -/
private theorem divisorOrder_sub {L : Z.Modules} [L.IsQuasicoherent] {U U' : Z.Opens}
    [Nonempty U] [Nonempty U'] (s : Γ(L, U)) (t : Γ(L, U'))
    (D E : AlgebraicCycle Z ℤ) (z : Z)
    (h : ∃ (V : Z.Opens) (_ : Nonempty V) (_ : z ∈ V) (_ : IsAffineOpen V)
      (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) (a : Z.functionField),
      a ≠ 0 ∧ D z = Z.ord a z ∧ genericGerm L U s = a • genericGerm L V (e 0))
    (h' : ∃ (W : Z.Opens) (_ : Nonempty W) (_ : z ∈ W) (_ : IsAffineOpen W)
      (e' : Module.Basis (Fin 1) Γ(Z, W) Γ(L, W)) (b : Z.functionField),
      b ≠ 0 ∧ E z = Z.ord b z ∧ genericGerm L U' t = b • genericGerm L W (e' 0)) :
    ∃ f : Z.functionField, f ≠ 0 ∧ genericGerm L U' t ≠ 0 ∧
      genericGerm L U s = f • genericGerm L U' t ∧ D z - E z = Z.ord f z := by
  obtain ⟨V, hnonV, hzV, hV, e, a, ha, hD, hs⟩ := h
  obtain ⟨W, hnonW, hzW, hW, e', b, hb, hE, ht⟩ := h'
  obtain ⟨g, hg, horder, hgen⟩ := genericFrame_transition hV hW e e' z hzV hzW
  have ht' : genericGerm L U' t = (b * g) • genericGerm L V (e 0) := by
    rw [ht, hgen, mul_smul]
  have ht0 : genericGerm L U' t ≠ 0 := by
    intro hz
    apply (mul_ne_zero hb hg)
    exact (genericFrame_bijective hV e).injective (ht'.symm.trans (by rw [hz, zero_smul]))
  refine ⟨a / (b * g), div_ne_zero ha (mul_ne_zero hb hg), ht0, ?_, ?_⟩
  · rw [hs, ht', ← mul_smul, div_mul_cancel₀ _ (mul_ne_zero hb hg)]
  · rw [hD, hE, Z.ord_div z ha (mul_ne_zero hb hg), Z.ord_mul hb hg, horder, add_zero]

/-- The difference of the divisors of two rational sections of a quasicoherent line is the
principal divisor of their rational ratio. The function is chosen in the common generic fiber,
so the same ratio works at every codimension-one point. -/
theorem IsRationalSectionDivisor.exists_ord_sub {L : Z.Modules} [L.IsQuasicoherent]
    {D E : AlgebraicCycle Z ℤ} (hD : IsRationalSectionDivisor L D)
    (hE : IsRationalSectionDivisor L E) :
    ∃ f : Z.functionField, f ≠ 0 ∧ ∀ z, D z - E z = Z.ord f z := by
  obtain ⟨U, s, hU, _, hDz, hD1⟩ := hD
  obtain ⟨U', t, hU', _, hEz, hE1⟩ := hE
  by_cases hz : ∃ z : Z, Order.coheight z = 1
  · obtain ⟨z, hz⟩ := hz
    have hr (y : Z) (hy : Order.coheight y = 1) := divisorOrder_sub s t D E y
      (divisorCoordinates s D y (hD1 y hy)) (divisorCoordinates t E y (hE1 y hy))
    obtain ⟨f, hf, ht, heq, _⟩ := hr z hz
    refine ⟨f, hf, fun y => ?_⟩
    by_cases hy : Order.coheight y = 1
    · obtain ⟨g, _, _, hg, hgy⟩ := hr y hy
      have hgf : g = f := smul_left_injective _ ht (hg.symm.trans heq)
      simpa only [hgf] using hgy
    · rw [hDz y hy, hEz y hy, sub_self, Z.ord_eq_zero_of_coheight_neq_one hy]
  · refine ⟨1, one_ne_zero, fun y => ?_⟩
    have hy : Order.coheight y ≠ 1 := fun he => hz ⟨y, he⟩
    rw [hDz y hy, hEz y hy, sub_self, Z.ord_eq_zero_of_coheight_neq_one hy]

end GenericFiber

section DivisorClass

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Extending a cycle by a closed immersion leaves its coefficients unchanged at image
points. -/
private theorem mapCycle_apply_closedImmersion (D : AlgebraicCycle Z ℤ) (z : Z) :
    D.map i Order.height Order.height (i z) = D z := by
  classical
  have hfiber : i ⁻¹' ({i z} : Set X) = {z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      i.isClosedEmbedding.isEmbedding.injective.eq_iff]
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  change (∑ᶠ x ∈ i ⁻¹' ({i z} : Set X),
    D x * (AlgebraicCycle.mapCoeff i Order.height Order.height x : ℤ)) = D z
  rw [hfiber, finsum_mem_singleton]
  simp [AlgebraicCycle.mapCoeff, height_image_closedImmersion, residueDegree_closedImmersion]

/-- The extension of a cycle vanishes outside the image of the closed immersion. -/
private theorem mapCycle_apply_not_mem_range (D : AlgebraicCycle Z ℤ) {x : X}
    (hx : x ∉ Set.range i) : D.map i Order.height Order.height x = 0 := by
  classical
  have hfiber : i ⁻¹' ({x} : Set X) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hx ⟨z, hz⟩
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  change (∑ᶠ z ∈ i ⁻¹' ({x} : Set X),
    D z * (AlgebraicCycle.mapCoeff i Order.height Order.height z : ℤ)) = 0
  simp [hfiber]

/-- Two divisors of rational sections of the same line give the same class after pushing
along any closed immersion of the integral base. -/
theorem IsRationalSectionDivisor.cycleClass_map_eq [IsNoetherian X]
    [IsIntegral Z] [IsLocallyNoetherian Z] {L : Z.Modules} [L.IsQuasicoherent]
    {D E : AlgebraicCycle Z ℤ} (hD : IsRationalSectionDivisor L D)
    (hE : IsRationalSectionDivisor L E) :
    cycleClass (D.map i Order.height Order.height) =
      cycleClass (E.map i Order.height Order.height) := by
  obtain ⟨f, hf, hsub⟩ := hD.exists_ord_sub hE
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.subset_closure
  change IsPrincipalCycle _
  refine ⟨Z, i, inferInstance, inferInstance, inferInstance, f, hf, ?_, ?_⟩
  · intro z
    change D.map i Order.height Order.height (i z) - E.map i Order.height Order.height (i z) = _
    rw [mapCycle_apply_closedImmersion, mapCycle_apply_closedImmersion, hsub]
  · intro x hx
    change D.map i Order.height Order.height x - E.map i Order.height Order.height x = 0
    rw [mapCycle_apply_not_mem_range i D hx, mapCycle_apply_not_mem_range i E hx, sub_self]

end DivisorClass

/-- The divisor first Chern operator is unique. Its value on each integral generator is
independent of the rational section chosen on the restricted line. -/
theorem IsFirstChernOperator.unique {X : Scheme.{u}} [IsNoetherian X] {L : X.Modules}
    {c d : AddMonoid.End (Group X)} (hc : IsFirstChernOperator L c)
    (hd : IsFirstChernOperator L d) : c = d := by
  apply hom_ext_subvarieties
  intro Z i _ _
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : ((Scheme.Modules.pullback i).obj L).IsLocallyFree := (hc.1.pullback i).isLocallyFree
  have : ((Scheme.Modules.pullback i).obj L).IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsLocallyFree (R := Z.ringCatSheaf)
      ((Scheme.Modules.pullback i).obj L)
  obtain ⟨D, hD, hDc⟩ := hc.2 Z i
  obtain ⟨E, hE, hEd⟩ := hd.2 Z i
  exact hDc.trans ((hD.cycleClass_map_eq i hE).trans hEd.symm)

end TasepSchubert.Chow
