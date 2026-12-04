/-
Copyright 2023-2026 Zushah
Licensed under the Apache License, Version 2.0; see LICENSE.md.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The generalized cross product

Given `n` tangent vectors `T 0, …, T (n - 1)` in `ℝⁿ⁺¹`, this file builds the vector `normal T`
whose `i`-th coordinate is `det [eᵢ | T]`, and proves the three facts that the flux formula needs:
- `inner_normal`: `⟪v, normal T⟫ = det [v | T]` for every vector `v`;
- `inner_tangent_normal`: `normal T` is perpendicular to every `T j`;
- `norm_normal`: `‖normal T‖ = √(det G)`, where `G i j = ⟪T i, T j⟫` is the Gram matrix.
Note that the ambient dimension is written `n + 1` (instead of `n`) so that a surface has exactly
`n` parameters.
-/

open Matrix
open scoped RealInnerProductSpace

namespace GeneralizedFlux

/--
Euclidean space `ℝⁿ`.
-/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/--
The square matrix `[v | T 0 | ⋯ | T (n - 1)]`, whose columns are `v` followed by the `T j`.
-/
def bordered (v : E (n + 1)) (T : Fin n → E (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => (Fin.cons v T : Fin (n + 1) → E (n + 1)) j i

@[simp] lemma bordered_zero (v : E (n + 1)) (T : Fin n → E (n + 1)) (i : Fin (n + 1)) :
    bordered v T i 0 = v i := rfl

@[simp] lemma bordered_succ (v : E (n + 1)) (T : Fin n → E (n + 1)) (i : Fin (n + 1))
    (j : Fin n) : bordered v T i j.succ = T j i := rfl

/--
The signed minor obtained by deleting row `i` from the matrix with columns `T j`.
-/
def cofactor (T : Fin n → E (n + 1)) (i : Fin (n + 1)) : ℝ :=
    (-1) ^ (i : ℕ) * (Matrix.of fun r j : Fin n => T j (i.succAbove r)).det

/--
Expanding `det [v | T]` along its first column.
-/
lemma det_bordered (v : E (n + 1)) (T : Fin n → E (n + 1)) :
        (bordered v T).det = ∑ i, v i * cofactor T i := by
    rw [det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (bordered v T).submatrix i.succAbove Fin.succ =
        Matrix.of fun r j : Fin n => T j (i.succAbove r) := rfl
    rw [h, bordered_zero, cofactor]
    ring

/--
The generalized cross product of `T 0, …, T (n - 1)`: its `i`-th coordinate is `det [eᵢ | T]`.
-/
noncomputable def normal (T : Fin n → E (n + 1)) : E (n + 1) :=
    WithLp.toLp 2 fun i => (bordered (EuclideanSpace.single i 1) T).det

lemma normal_apply (T : Fin n → E (n + 1)) (i : Fin (n + 1)) :
        normal T i = cofactor T i := by
    simp [normal, det_bordered]

/--
Pairing with the generalized cross product is the same as putting `v` in the first column.
-/
theorem inner_normal (v : E (n + 1)) (T : Fin n → E (n + 1)) :
        ⟪v, normal T⟫ = (bordered v T).det := by
    rw [det_bordered, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normal_apply]
    simp [mul_comm]

/--
The generalized cross product is perpendicular to every tangent vector.
-/
theorem inner_tangent_normal (T : Fin n → E (n + 1)) (j : Fin n) :
        ⟪T j, normal T⟫ = 0 := by
    rw [inner_normal]
    exact det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun i => by simp

/--
The Gram matrix `G = DφᵀDφ` of the tangent vectors.
-/
noncomputable def gram (T : Fin n → E (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ⟪T i, T j⟫

/--
If `v` is perpendicular to every `T j`, then `det [v | T]² = ‖v‖² · det G`, because
`[v | T]ᵀ [v | T]` is block diagonal.
-/
lemma det_bordered_sq (v : E (n + 1)) (T : Fin n → E (n + 1)) (hv : ∀ j, ⟪T j, v⟫ = 0) :
        (bordered v T).det ^ 2 = ‖v‖ ^ 2 * (gram T).det := by
    have hM : (bordered v T)ᵀ * bordered v T = Matrix.of fun i j =>
        ⟪(Fin.cons v T : Fin (n + 1) → E (n + 1)) i, (Fin.cons v T : Fin (n + 1) → E (n + 1)) j⟫ := by
        ext i j
        simp [Matrix.mul_apply, bordered, PiLp.inner_apply, mul_comm]
    have hsq : (bordered v T).det ^ 2 = ((bordered v T)ᵀ * bordered v T).det := by
        rw [det_mul, det_transpose, sq]
    have hG : (Matrix.of fun i j => ⟪(Fin.cons v T : Fin (n + 1) → E (n + 1)) i,
        (Fin.cons v T : Fin (n + 1) → E (n + 1)) j⟫).submatrix (Fin.succAbove 0) Fin.succ =
        gram T := by
        ext i j
        simp [gram]
    rw [hsq, hM, det_succ_column_zero, Fin.sum_univ_succ, hG]
    simp [hv]

/--
There is always a nonzero vector perpendicular to `n` vectors in `ℝⁿ⁺¹`.
-/
lemma exists_perp (T : Fin n → E (n + 1)) : ∃ v : E (n + 1), v ≠ 0 ∧ ∀ j, ⟪T j, v⟫ = 0 := by
    set K := Submodule.span ℝ (Set.range T) with hK
    have hle : Module.finrank ℝ K ≤ n :=
        (finrank_range_le_card (R := ℝ) T).trans_eq (Fintype.card_fin n)
    have hadd := K.finrank_add_finrank_orthogonal
    have hE : Module.finrank ℝ (E (n + 1)) = n + 1 := by simp
    have hne : Kᗮ ≠ ⊥ := by
        intro h
        rw [h, finrank_bot, hE] at hadd
        omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv0, fun j => (Submodule.mem_orthogonal K v).1 hv _
        (Submodule.subset_span (Set.mem_range_self j))⟩

/--
`‖normal T‖² = det G`.
-/
theorem norm_normal_sq (T : Fin n → E (n + 1)) : ‖normal T‖ ^ 2 = (gram T).det := by
    by_cases hN : normal T = 0
    ·
        obtain ⟨v, hv0, hv⟩ := exists_perp T
        have h := det_bordered_sq v T hv
        rw [← inner_normal, hN, inner_zero_right] at h
        have hv' : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv0)
        have hG : (gram T).det = 0 := by
            rcases mul_eq_zero.1 (h.symm.trans (by norm_num)) with h' | h'
            · exact absurd h' hv'
            · exact h'
        simp [hN, hG]
    ·
        have h := det_bordered_sq (normal T) T (inner_tangent_normal T)
        rw [← inner_normal, real_inner_self_eq_norm_sq, sq (‖normal T‖ ^ 2)] at h
        exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hN)) h

/--
The length of the generalized cross product is the area element `√(det G)`.
-/
theorem norm_normal (T : Fin n → E (n + 1)) : ‖normal T‖ = √(gram T).det := by
    rw [← norm_normal_sq, Real.sqrt_sq (norm_nonneg _)]

/--
For linearly independent tangent vectors the generalized cross product is nonzero, so it really
does determine a normal direction.
-/
theorem normal_ne_zero {T : Fin n → E (n + 1)} (hT : LinearIndependent ℝ T) : normal T ≠ 0 := by
    intro hN
    obtain ⟨v, hv⟩ := exists_linearIndependent_cons_of_lt_finrank hT (by simp)
    have hcol : LinearIndependent ℝ (bordered v T).col :=
        hv.map' (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap (LinearEquiv.ker _)
    have hdet : (bordered v T).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hcol)).ne_zero
    rw [← inner_normal, hN, inner_zero_right] at hdet
    exact hdet rfl

/--
Check that in `ℝ³` the generalized cross product is just the cross product.
-/
theorem normal_eq_crossProduct (a b : E 3) :
        (normal ![a, b]).ofLp = a.ofLp ⨯₃ b.ofLp := by
    ext i
    fin_cases i <;>
        simp [normal_apply, cofactor, det_fin_two, cross_apply, Fin.succAbove] <;> ring

end GeneralizedFlux
