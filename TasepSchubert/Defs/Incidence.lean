/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Attr

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Logic.Equiv.Defs

/-!
# Flag and matrix incidence loci

These are the complex points of the constructions in Sections 4–6. The copies of `E` are
indexed by their actual degrees `0, …, m`. A row, column, move, particle label, or site indexed by
`i : Fin k` has paper index `i.val + 1`. In contrast, the flag step indexed by `j : Fin (s + 1)`
is `W_j`, of dimension `j.val`.
-/

@[expose] public section

namespace TasepSchubert

/-- The coordinate space of dimension `n - 1`, used for each of `X` and `E`. -/
abbrev CoordinateSpace (n : ℕ) := Fin (n - 1) → ℂ

/-- The coordinate flag step `U_a` or `E_a`, spanned by the first `a` coordinate vectors. -/
noncomputable def coordinateFlag (n a : ℕ) : Submodule ℂ (CoordinateSpace n) :=
  Pi.spanSubset ℂ {i | i.val < a}

/-- The space `V = E ⊕ zE ⊕ … ⊕ z^m E` in its degree and column coordinates. -/
abbrev ShiftSpace (n m : ℕ) := (Fin (m + 1) × Fin (n - 1)) → ℂ

/-- The copy `z^l E_a` of a coordinate flag step in degree `l`. -/
noncomputable def degreeFlag (n m : ℕ) (l : Fin (m + 1)) (a : ℕ) :
    Submodule ℂ (ShiftSpace n m) :=
  Pi.spanSubset ℂ {i | i.1 = l ∧ i.2.val < a}

/-- Multiplication by `z`: the output in degree zero is zero, and degree `l + 1` reads degree `l`.
In particular, the input in degree `m` is discarded. -/
def shiftT (n m : ℕ) : ShiftSpace n m →ₗ[ℂ] ShiftSpace n m :=
  LinearMap.pi fun i ↦ Fin.cases 0 (fun l ↦ LinearMap.proj (l.castSucc, i.2)) i.1

/-- The ambient space `B_j = E_{b_j+1} + T W_{lambda_j}` for the next flag step, with
`b = b_j` and `W = W_{lambda_j}`. The sum is direct since the image of `T` has no degree zero. -/
noncomputable def towerBound {n m : ℕ} (b : ℕ) (W : Submodule ℂ (ShiftSpace n m)) :
    Submodule ℂ (ShiftSpace n m) :=
  degreeFlag n m 0 (b + 1) ⊔ W.map (shiftT n m)

/-- A point of the tower at stage `s`: a flag through `W_s` in the ambient space `V`.
The tower in the paper has `s = m`; allowing smaller `s` keeps the ambient space fixed. -/
@[tasep_schubert "def_flag"]
structure TowerFlag (n m : ℕ) {s : ℕ} (b : Fin s → ℕ)
    (lam : Fin s → Fin (s + 1)) where
  /-- The subspaces `W_j`, including `W_0`. -/
  space : Fin (s + 1) → Submodule ℂ (ShiftSpace n m)
  /-- The initial subspace is zero. -/
  zero : space 0 = ⊥
  /-- The subspaces are nested. -/
  mono : Monotone space
  /-- Each subspace has dimension equal to its flag index. -/
  dim : ∀ j, Module.finrank ℂ (space j) = j.val
  /-- The step with paper index `j + 1` lies in its prescribed `B_{j+1}`. -/
  le_bound : ∀ j : Fin s, space j.succ ≤ towerBound (b j) (space (lam j))

/-- The quotient `B / (A ∩ B)` of subspaces in a common ambient space; this is `B / A` when
`A ≤ B`. In the tower take `B = B_j` and `A = W_{j-1}`. -/
abbrev subspaceQuotient {n m : ℕ} (B A : Submodule ℂ (ShiftSpace n m)) :=
  B ⧸ A.comap B.subtype

/-- The affine space `M` of bilinear forms, viewed as matrices `M_0, …, M_m`. -/
abbrev MatrixTuple (n m : ℕ) := Fin (m + 1) → Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ

/-- Evaluation of a matrix tuple on a vector of `V`, keeping only its first `a` rows.
The kernel consists of vectors that the associated bilinear form pairs to zero with `U_a`. -/
def matrixRows {n m : ℕ} (M : MatrixTuple n m) (a : ℕ) :
    ShiftSpace n m →ₗ[ℂ] ({p : Fin (n - 1) // p.val < a} → ℂ) :=
  (show Matrix {p : Fin (n - 1) // p.val < a} (Fin (m + 1) × Fin (n - 1)) ℂ from
    fun p i ↦ M i.1 p.val i.2).mulVecLin

/-- The candidate recovered subspace in `B_j`, cut out by the first `a = n - 1 - d_j` rows. -/
def recoverySpace {n m : ℕ} (M : MatrixTuple n m) (a : ℕ)
    (B : Submodule ℂ (ShiftSpace n m)) : Submodule ℂ (ShiftSpace n m) :=
  B ⊓ LinearMap.ker (matrixRows M a)

/-- The incidence `Z`: the form vanishes on `U_{n-1-d_j} × W_j` for every positive step `j`. -/
@[tasep_schubert "def_incidence"]
def incidenceZ {n m : ℕ} (b d : Fin m → ℕ) (lam : Fin m → Fin (m + 1)) :
    Set (MatrixTuple n m × TowerFlag n m b lam) :=
  {p | ∀ j : Fin m, p.2.space j.succ ≤ LinearMap.ker (matrixRows p.1 (n - 1 - d j))}

/-- The matrix locus `X`, obtained by forgetting the flag in `Z`. -/
@[tasep_schubert "def_matrix_image"]
def matrixLocus {n m : ℕ} (b d : Fin m → ℕ) (lam : Fin m → Fin (m + 1)) :
    Set (MatrixTuple n m) :=
  Prod.fst '' incidenceZ (n := n) b d lam

/-- The multiplicity `mu_c(h)` of label `h`: its number of moves plus one if it lies strictly
after site `c` in the final word. -/
def siteMultiplicity {n m : ℕ} (w : Equiv.Perm (Fin n)) (moved : Fin m → Fin n)
    (c h : Fin n) : ℕ :=
  (Finset.univ.filter fun j ↦ moved j = h).card + if c < w.symm h then 1 else 0

/-- The site space `V_c`, with basis vectors `z^l e_{n+1-h}` for `l < mu_c(h)`.
Embedding a zero-based column into `Fin n` and reversing gives the corresponding label. -/
@[tasep_schubert "def_site_space"]
noncomputable def siteSpace {n m : ℕ} (w : Equiv.Perm (Fin n)) (moved : Fin m → Fin n)
    (c : Fin n) : Submodule ℂ (ShiftSpace n m) :=
  Pi.spanSubset ℂ {i | i.1.val < siteMultiplicity w moved c (i.2.castLE (Nat.sub_le n 1)).rev}

/-- The ambient space of the marked incidence, with `p` giving the cutoffs `p_c`.
Each one-dimensional factor `Ω_c` is identified with `ℂ` as a vector space here; this type
records the underlying points, not the torus action. -/
abbrev MarkedMatrixSpace {n m : ℕ} (w : Equiv.Perm (Fin n)) (moved : Fin m → Fin n)
    (p : Fin n → ℕ) :=
  MatrixTuple n m ×
    ((c : Fin n) → siteSpace w moved c × Module.Dual ℂ (coordinateFlag n (p c)))

/-- The marked incidence: besides the matrix incidence, `κ_c` lies in `W_{q_c}`
and `χ_c` vanishes for every site `c`. -/
def markedIncidenceZ {n m : ℕ} (b d : Fin m → ℕ) (lam : Fin m → Fin (m + 1))
    (w : Equiv.Perm (Fin n)) (moved : Fin m → Fin n)
    (p : Fin n → ℕ) (q : Fin n → Fin (m + 1)) :
    Set (MarkedMatrixSpace w moved p × TowerFlag n m b lam) :=
  {a | (a.1.1, a.2) ∈ incidenceZ b d lam ∧
    ∀ c, ((a.1.2 c).1 : ShiftSpace n m) ∈ a.2.space (q c) ∧ (a.1.2 c).2 = 0}

/-- The marked matrix locus, obtained by forgetting the flag in the marked incidence. -/
@[tasep_schubert "def_marked_image"]
def markedMatrixLocus {n m : ℕ} (b d : Fin m → ℕ) (lam : Fin m → Fin (m + 1))
    (w : Equiv.Perm (Fin n)) (moved : Fin m → Fin n)
    (p : Fin n → ℕ) (q : Fin n → Fin (m + 1)) : Set (MarkedMatrixSpace w moved p) :=
  Prod.fst '' markedIncidenceZ b d lam w moved p q

end TasepSchubert
