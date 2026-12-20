/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TasepSchubert.Defs.AffineGeometry
public import TasepSchubert.Defs.Chow
public import TasepSchubert.Definitions

/-!
# Chern operators and finite-dimensional models for characters

These are proposed inputs for review, not assumptions of the proof library. Chow classes live
in the additive cycle quotient; a Chern class acts on this group by an endomorphism. In
particular, the projection formula below does not require a multiplication on Chow homology.
-/

@[expose] public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow
open scoped AlgebraicGeometry

universe u

namespace Chow

/-- Flat inverse image on cycles modulo rational equivalence. The scheme-theoretic inverse
image of an integral generator carries its generic lengths, not necessarily multiplicity one. -/
def IsFlatPullbackOperator {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) (pull : Group Y →+ Group X) : Prop :=
  Flat f ∧ ∀ (Z : Scheme.{u}) (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z],
    ∃ D : AlgebraicCycle (Limits.pullback f i) ℤ, IsFundamentalCycle D ∧
      pull (subvarietyClass i) = cycleClass (D.map (Limits.pullback.fst f i)
        Order.height Order.height)

/-- Chern operators for a bundle of locally constant rank. On a finite open-and-closed
partition of constant rank, they act by the existing Chern families on the Chow summands.
The inclusions of summands are specified by their action on cycles, not chosen abstractly. -/
def IsGradedChernAction {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] (E : X.Modules)
    (C : ℕ → AddMonoid.End (Group X)) : Prop :=
  IsVectorBundle E ∧ ∃ (m : ℕ) (Z : Fin m → Scheme.{u}) (i : ∀ j, Z j ⟶ X),
    (∀ x : X, ∃! j, x ∈ Set.range (i j)) ∧ ∀ j,
    ∃ (_ : IsNoetherian (Z j)) (_ : IsClosedImmersion (i j)) (_ : IsOpenImmersion (i j))
      (r : ℕ) (D : ℕ → AddMonoid.End (Group (Z j))) (inc : Group (Z j) →+ Group X),
      IsChernFamily (i j ≫ s) ((Scheme.Modules.pullback (i j)).obj E) r D ∧
      IsProperPushforwardOperator s (i j) inc ∧ ∀ k a, C k (inc a) = inc (D k a)

end Chow

/-- Fulton, *Intersection Theory*, 2nd ed., Theorem 3.2(b)–(e). Integral Chern operators
commute, satisfy the proper projection and flat pullback formulas, and multiply in short
exact sequences. Endomorphism multiplication is composition. -/
def ChernIdentitiesInput : Prop :=
  ∀ {K : Type u} [Field K] {Y : Scheme.{u}} [IsNoetherian Y]
    (s : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s],
    (∀ (E F : Y.Modules) (C D : ℕ → AddMonoid.End (Chow.Group Y)),
      IsGradedChernAction s E C → IsGradedChernAction s F D → ∀ i j, Commute (C i) (D j)) ∧
    (∀ {X : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) [IsProper f]
      (E : Y.Modules) (C : ℕ → AddMonoid.End (Chow.Group Y))
      (D : ℕ → AddMonoid.End (Chow.Group X)) (push : Chow.Group X →+ Chow.Group Y),
      IsGradedChernAction s E C →
      IsGradedChernAction (f ≫ s) ((Scheme.Modules.pullback f).obj E) D →
      IsProperPushforwardOperator s f push → ∀ j a, push (D j a) = C j (push a)) ∧
    (∀ {X : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) [LocallyOfFiniteType (f ≫ s)]
      (E : Y.Modules) (C : ℕ → AddMonoid.End (Chow.Group Y))
      (D : ℕ → AddMonoid.End (Chow.Group X)) (pull : Chow.Group Y →+ Chow.Group X),
      IsGradedChernAction s E C →
      IsGradedChernAction (f ≫ s) ((Scheme.Modules.pullback f).obj E) D →
      (∃ d : ℕ, ∀ (y : Y) (z : f.fiber y), z ∈ genericPoints (f.fiber y) →
        Order.height z = d) → IsFlatPullbackOperator f pull →
      ∀ j a, pull (C j a) = D j (pull a)) ∧
    ∀ (S : ShortComplex Y.Modules) (A B C : ℕ → AddMonoid.End (Chow.Group Y)),
      S.ShortExact → IsGradedChernAction s S.X₁ A → IsGradedChernAction s S.X₂ B →
      IsGradedChernAction s S.X₃ C →
      ∀ k, B k = ∑ i ∈ Finset.range (k + 1), A i * C (k - i)

namespace Chow

/-- The components of a section in an affine frame are a regular sequence in the local ring
at every point of its zero scheme. Away from the zero scheme no regularity test is required. -/
def IsRegularSection {X : Scheme.{u}} (E : X.Modules) (r : ℕ) (σ : Γ(E, ⊤))
    (I : X.IdealSheafData) : Prop :=
  IsMaximalMinorsIdeal (r := r) E (fun _ : Fin 1 => σ) I ∧
    ∀ x ∈ I.support, ∃ (U : X.affineOpens) (hx : x ∈ U.val)
      (e : Module.Basis (Fin r) Γ(X, U.val) Γ(E, U.val)),
      RingTheory.Sequence.IsRegular (X.presheaf.stalk x)
        (List.ofFn fun j => X.presheaf.germ U.val x hx
          (e.repr (E.presheaf.map (homOfLE le_top : U.val ⟶ ⊤).op σ) j))

end Chow

/-- Fulton, *Intersection Theory*, 2nd ed., Example 3.2.16(ii) and Proposition 14.1(c):
the zero scheme of a regular section has pure expected codimension and its fundamental cycle
pushes to the top Chern operator applied to the fundamental class of the pure-dimensional base. -/
def RegularSectionInput : Prop :=
  ∀ {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] (d : ℕ),
    (∀ x ∈ genericPoints X, Order.height x = d) →
    ∀ (E : X.Modules) (r : ℕ) (C : ℕ → AddMonoid.End (Chow.Group X)),
    IsChernFamily s E r C →
    ∀ (σ : Γ(E, ⊤)) (I : X.IdealSheafData), IsRegularSection E r σ I →
    (∀ z ∈ genericPoints I.subscheme, Order.height z + r = d) ∧
      ∀ D : AlgebraicCycle X ℤ, IsFundamentalCycle D → ∃ Z : AlgebraicCycle I.subscheme ℤ,
        IsFundamentalCycle Z ∧ cycleClass (Z.map I.subschemeι Order.height Order.height) =
          C r (cycleClass D)

namespace Chow

open Scheme.Modules

/-- The total space of `E` represents sections of its pullbacks. The source of each section is
written as the pullback of the trivial line, so comparison along a composite is canonical. -/
def IsVectorBundleProjection {X V : Scheme.{u}} (p : V ⟶ X) (E : X.Modules) : Prop :=
  let O : X.Modules := SheafOfModules.free (ULift.{u} Unit)
  ∃ v : (pullback p).obj O ⟶ (pullback p).obj E,
    ∀ (T : Scheme.{u}) (f : T ⟶ X) (t : (pullback f).obj O ⟶ (pullback f).obj E),
      ∃! g : T ⟶ V, ∃ h : g ≫ p = f,
        (pullback g).map v ≫ (pullbackComp g p).hom.app E ≫ (pullbackCongr h).hom.app E =
          (pullbackComp g p).hom.app O ≫ (pullbackCongr h).hom.app O ≫ t

end Chow

/-- Fulton, *Intersection Theory*, 2nd ed., Theorem 3.3(a). Flat pullback to a vector bundle
is an additive isomorphism, carrying `A_k(X)` onto `A_{k+r}(V)` in rank `r`. -/
def VectorBundlePullbackInput : Prop :=
  ∀ {K : Type u} [Field K] {X V : Scheme.{u}} [IsNoetherian X] [IsNoetherian V]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    (E : X.Modules) (r : ℕ) (p : V ⟶ X), HasRank E r → IsVectorBundleProjection p E →
    ∃ e : Chow.Group X ≃+ Chow.Group V, IsFlatPullbackOperator p e.toAddMonoidHom ∧
      (∀ k, (classesInDimension X k).map e.toAddMonoidHom = classesInDimension V (k + r)) ∧
      ∀ k < r, classesInDimension V k = ⊥

namespace MixedSpace

open MvPolynomial

variable {r N : ℕ} {ι : Type}

/-- Coordinates on the chart of the associated bundle over `(ℙᴺ)^r` where homogeneous
coordinate `p j` of factor `j` has been normalized to one. The right summand indexes fibers. -/
abbrev Variables (ι : Type) (p : Fin r → Fin (N + 1)) :=
  (Σ j, {k : Fin (N + 1) // k ≠ p j}) ⊕ ι

/-- The affine chart with the chosen pivots. -/
noncomputable abbrev chartScheme (ι : Type) (p : Fin r → Fin (N + 1)) : Scheme :=
  Spec (CommRingCat.of (MvPolynomial (Variables ι p) ℂ))

/-- A point over any test algebra, specified by normalized homogeneous and fiber coordinates. -/
noncomputable def chartPoint {R : Type} [CommRing R] [Algebra ℂ R] (p : Fin r → Fin (N + 1))
    (b : Fin r → Fin (N + 1) → R) (z : ι → R) :
    Spec (CommRingCat.of R) ⟶ chartScheme ι p :=
  Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap ℂ R) (Sum.elim (fun q => b q.1 q.2.val) z)))

/-- The standard affine atlas of the sum of the character lines `𝒪(wᵢ₁,…,wᵢᵣ)` over
`(ℙᴺ)^r`. Changing a homogeneous representative by units `tⱼ` changes the fiber coordinates
by the indicated characters. Testing on rings, not just fields, specifies the scheme gluing. -/
structure Model (w : ι → Fin r →₀ ℤ) (N : ℕ) where
  /-- Total space of the associated vector bundle. -/
  V : Scheme
  /-- Structure over the ground field. -/
  s : V ⟶ Spec (CommRingCat.of ℂ)
  /-- The total space is Noetherian. -/
  [noetherian : IsNoetherian V]
  /-- The total space is integral. -/
  [integral : IsIntegral V]
  /-- One affine chart for each choice of pivots. -/
  chart (p : Fin r → Fin (N + 1)) : chartScheme ι p ⟶ V
  /-- The charts are over the complex base point. -/
  over (p) : chart p ≫ s = Spec.map (CommRingCat.ofHom MvPolynomial.C)
  /-- Every chart embeds as an open subscheme. -/
  isOpen (p) : IsOpenImmersion (chart p)
  /-- The pivot charts cover the total space. -/
  covers (x : V) : ∃ p, x ∈ Set.range (chart p)
  /-- Transition law for base and fiber coordinates on overlaps. -/
  transition {R : Type} [CommRing R] [Algebra ℂ R] (p q : Fin r → Fin (N + 1))
      (b b' : Fin r → Fin (N + 1) → R) (z z' : ι → R)
      (hb : ∀ j, b j (p j) = 1) (hb' : ∀ j, b' j (q j) = 1) :
      chartPoint p b z ≫ chart p = chartPoint q b' z' ≫ chart q ↔
        ∃ t : Fin r → Rˣ, (∀ j k, b' j k = t j * b j k) ∧
          ∀ i, z' i = ↑(∏ j, t j ^ w i j) * z i

attribute [instance] Model.noetherian Model.integral

/-- Extension of a polynomial ideal to the structure sheaf of a pivot chart. -/
noncomputable def chartIdeal (p : Fin r → Fin (N + 1))
    (J : Ideal (MvPolynomial (Variables ι p) ℂ)) : (chartScheme ι p).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (J.map (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Variables ι p) ℂ))).inv.hom)

/-- The associated subscheme is cut out on each chart by the original ideal in the fiber
variables, with no reduction of the scheme structure. -/
def Model.IsAssociatedIdeal {w : ι → Fin r →₀ ℤ} (M : Model w N)
    (I : Ideal (MvPolynomial ι ℂ)) (J : M.V.IdealSheafData) : Prop :=
  ∀ p, J.comap (M.chart p) = chartIdeal p (I.map (rename Sum.inr).toRingHom)

/-- Equation of homogeneous coordinate zero in factor `j` on a normalized chart. -/
noncomputable def hyperplaneEquation (p : Fin r → Fin (N + 1)) (j : Fin r) :
    MvPolynomial (Variables ι p) ℂ :=
  if h : (0 : Fin (N + 1)) = p j then 1 else X (.inl ⟨j, 0, h⟩)

/-- The positive basis character is the hyperplane line: it has a section cutting out
the inverse image of the coordinate hyperplane of the corresponding projective factor. -/
def Model.IsHyperplaneLine {w : ι → Fin r →₀ ℤ} (M : Model w N) (j : Fin r)
    (L : M.V.Modules) : Prop :=
  HasRank L 1 ∧ ∃ (σ : Γ(L, ⊤)) (H : M.V.IdealSheafData),
    IsMaximalMinorsIdeal (r := 1) L (fun _ : Fin 1 => σ) H ∧
    ∀ p, H.comap (M.chart p) = chartIdeal p (Ideal.span {hyperplaneEquation p j})

/-- Only the components of ambient codimension `c` contribute to the top-dimensional cycle;
their coefficients are lengths at generic points, including for nonreduced schemes. -/
def IsLeadingCycle {V : Scheme} (J : V.IdealSheafData) (c : ℕ)
    (D : AlgebraicCycle J.subscheme ℤ) : Prop :=
  ∃ F : AlgebraicCycle J.subscheme ℤ, IsFundamentalCycle F ∧ ∀ x : J.subscheme,
    (Order.coheight (J.subschemeι x) = c → D x = F x) ∧
    (Order.coheight (J.subschemeι x) ≠ c → D x = 0)

end MixedSpace

/-- Cid-Ruiz, Li and Matherne, *Log-concavity of polynomials arising from equivariant
cohomology*, arXiv:2411.17572v4, Remark 4.1 (multidegree assertion), in the finite models
of §5.2 of the TASEP paper. Evaluate characters as hyperplane Chern operators on the total
space of the associated bundle. A projective dimension at least the degree tested avoids
truncation; nonreduced schemes use the leading fundamental cycle. -/
def MultidegreeClassInput : Prop :=
  ∀ {r : ℕ} {ι : Type} [Fintype ι] (w : ι → Fin r →₀ ℤ) (N : ℕ),
    Nonempty (MixedSpace.Model w N) ∧ ∀ (M : MixedSpace.Model w N)
      (e : (Fin r →₀ ℤ) ≃+ (Fin r →₀ ℤ)),
      (∃ v : ι → Fin r →₀ ℕ, ∀ i, v i ≠ 0 ∧
        AffineGeometry.integralWeight (v i) = e (w i)) →
      ∀ (I : Ideal (MvPolynomial ι ℂ)), AffineGeometry.IsTorusInvariant w I →
      ∀ c ≤ N, (I = ⊤ ∨ AffineGeometry.HasCodimension I c) →
      ∃ (J : M.V.IdealSheafData) (D : AlgebraicCycle J.subscheme ℤ)
        (L : Fin r → M.V.Modules) (h : Fin r → AddMonoid.End (Chow.Group M.V)),
        M.IsAssociatedIdeal I J ∧ MixedSpace.IsLeadingCycle J c D ∧
        (∀ j, M.IsHyperplaneLine j (L j) ∧ IsFirstChernOperator (L j) (h j)) ∧
        (∃ P : MvPolynomial (Fin r) ℤ, P.totalDegree ≤ c ∧
          AffineGeometry.HasTorusMultidegree w I e P) ∧
        ∀ P : MvPolynomial (Fin r) ℤ, P.totalDegree ≤ N →
          (AffineGeometry.HasTorusMultidegree w I e P ↔
            cycleClass (D.map J.subschemeι Order.height Order.height) =
              (evalOperators h P) (subvarietyClass (𝟙 M.V)))

end TasepSchubert
