/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.CovolumeInputs
public import TasepSchubert.Defs.MatrixDegeneration
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Adjoining zero coordinates to an irreducible locus

Sections 2.4 and 7.1 multiply the reduced multidegree by a product of linear forms. They do
not require closure of covolume polynomials under arbitrary products: each linear factor is
the normal character of a new coordinate line, and one takes the origin in all these lines.
-/

public section

namespace TasepSchubert

open MvPolynomial AffineGeometry MatrixDegeneration

/-- Taking the product of a prime closed subscheme with the origin in a finite list of
coordinate lines preserves primality, without any radical or reduction of the product ideal. -/
theorem coordinateProductIdeal_univ_isPrime {ι α K : Type*} [CommRing K] [Fintype α]
    (I : Ideal (MvPolynomial ι K)) (hI : I.IsPrime) :
    (coordinateProductIdeal I (Finset.univ : Finset α)).IsPrime := by
  classical
  let r : MvPolynomial (ι ⊕ α) K →ₐ[K] MvPolynomial ι K := aeval (Sum.elim X (fun _ => 0))
  let s : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ α) K := rename Sum.inl
  let J := coordinateProductIdeal I (Finset.univ : Finset α)
  let π : MvPolynomial (ι ⊕ α) K →ₐ[K] _ := Ideal.Quotient.mkₐ K J
  have hrs : r.comp s = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [r, s]
  have hleft {p} (hp : p ∈ I) : s p ∈ J :=
    (show I.map s.toRingHom ≤ J from le_sup_left) (Ideal.mem_map_of_mem _ hp)
  have hright (a : α) : X (Sum.inr a) ∈ J := by
    unfold J coordinateProductIdeal
    apply le_sup_right (a := I.map s.toRingHom)
    apply Ideal.subset_span
    exact ⟨a, Finset.mem_univ a, rfl⟩
  have hmod : (π.comp s).comp r = π := by
    apply MvPolynomial.algHom_ext
    rintro (i | a)
    · simp [r, s]
    · simpa [r, π, Ideal.Quotient.mkₐ_eq_mk] using
        ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (hright a)).symm
  suffices hJ : J = I.comap r.toRingHom by
    change J.IsPrime
    rw [hJ]
    exact Ideal.comap_isPrime _ _
  apply le_antisymm
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro p hp
      change (r.comp s) p ∈ I
      simpa [hrs] using hp
    · rintro _ ⟨a, _, rfl⟩
      change r (X (Sum.inr a)) ∈ I
      simp [r]
  · intro p hp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    change π p = 0
    rw [← DFunLike.congr_fun hmod p]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr (hleft hp)

/-- A prime multidegree times the normal characters of extra zero coordinates is covolume.
The two geometric hypotheses are exactly the coordinate-product and positive-weight inputs. -/
theorem isCovolume_multidegree_mul_characters (hgeom : MultidegreeCovolumeInput)
    (hprod : CoordinateProductMultidegreeInput.{0, 0, 0}) {ι α χ : Type}
    [Fintype ι] [Fintype α]
    [Finite χ] (w : ι → χ →₀ ℕ) (v : α → χ →₀ ℕ) (hv : ∀ a, v a ≠ 0)
    {I : Ideal (MvPolynomial ι ℂ)} (hI : I.IsPrime) {P : MvPolynomial χ ℤ}
    (hP : HasPositiveMultidegree w I P) :
    IsCovolume (MvPolynomial.map (Int.castRingHom ℝ)
      (P * ∏ a, characterForm (integralWeight (v a)))) := by
  let := Fintype.ofFinite χ
  let z : ι ⊕ α → χ →₀ ℕ := Sum.elim w v
  apply hgeom z _ _ (coordinateProductIdeal_univ_isPrime I hI)
  exact hprod (ι := ι) (α := α) (χ := χ) z I Finset.univ P hv hP

end TasepSchubert
