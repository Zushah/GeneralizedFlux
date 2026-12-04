/-
Copyright 2023-2026 Zushah
Licensed under the Apache License, Version 2.0; see LICENSE.md.
-/
import GeneralizedFlux.Normal
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The generalized flux formula

`flux F φ U` is the textbook definition `∫ (F · n̂) dS` with `dS = √(det G) du`. Wherever the
tangent vectors are linearly independent, `n̂ = unitNormal` is the unit vector perpendicular to
them (`norm_unitNormal`, `inner_tangent_unitNormal`) with `det [n̂ | T] > 0`
(`det_unitNormal_pos`). The main result, `flux_eq_integral_det`, rewrites it as
`∫ det [F(φ(u)) | ∂₁φ | ⋯ | ∂ₙφ] du`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace GeneralizedFlux

variable {n : ℕ}

/--
The unit normal `n̂ = N / ‖N‖`, where `N` is the generalized cross product.
-/
noncomputable def unitNormal (T : Fin n → E (n + 1)) : E (n + 1) :=
    ‖normal T‖⁻¹ • normal T

/--
The area element `dS/du = √(det G)`.
-/
noncomputable def areaElement (T : Fin n → E (n + 1)) : ℝ :=
  √(gram T).det

/--
`n̂` has length one wherever the parameterization is regular.
-/
theorem norm_unitNormal {T : Fin n → E (n + 1)} (hT : LinearIndependent ℝ T) :
        ‖unitNormal T‖ = 1 := by
    rw [unitNormal, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (normal_ne_zero hT))

/--
`n̂` is perpendicular to the surface.
-/
theorem inner_tangent_unitNormal (T : Fin n → E (n + 1)) (j : Fin n) :
        ⟪T j, unitNormal T⟫ = 0 := by
    rw [unitNormal, inner_smul_right, inner_tangent_normal, mul_zero]

/--
`n̂` is on the positive side: `det [n̂ | T] > 0` wherever the parameterization is regular.
-/
theorem det_unitNormal_pos {T : Fin n → E (n + 1)} (hT : LinearIndependent ℝ T) :
        0 < (bordered (unitNormal T) T).det := by
    have hN : 0 < ‖normal T‖ := norm_pos_iff.2 (normal_ne_zero hT)
    rw [← inner_normal, unitNormal, real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity

/--
The pointwise identity behind the formula: `(v · n̂) dS = det [v | T] du`.
-/
theorem inner_unitNormal_mul_areaElement (v : E (n + 1)) (T : Fin n → E (n + 1)) :
        ⟪v, unitNormal T⟫ * areaElement T = (bordered v T).det := by
    rw [areaElement, ← norm_normal, unitNormal, inner_smul_right, ← inner_normal]
    by_cases hN : normal T = 0
    ·
        simp [hN]
    ·
        have h : ‖normal T‖ ≠ 0 := norm_ne_zero_iff.2 hN
        field_simp

/--
The tangent vectors `∂₁φ, …, ∂ₙφ` at the parameter `u`.
-/
noncomputable def partials (φ : E n → E (n + 1)) (u : E n) : Fin n → E (n + 1) :=
    fun j => fderiv ℝ φ u (EuclideanSpace.single j 1)

/--
The flux of `F` through the surface parameterized by `φ : U → ℝⁿ⁺¹`, defined as the surface
integral `∫ (F · n̂) dS` with `dS = √(det G) du`.
-/
noncomputable def flux (F : E (n + 1) → E (n + 1)) (φ : E n → E (n + 1)) (U : Set (E n)) : ℝ :=
    ∫ u in U, ⟪F (φ u), unitNormal (partials φ u)⟫ * areaElement (partials φ u)

/--
The flux of `F` through the surface parameterized by `φ` is
`∫ det [F(φ(u)) | ∂₁φ(u) | ⋯ | ∂ₙφ(u)] du`.
-/
theorem flux_eq_integral_det (F : E (n + 1) → E (n + 1)) (φ : E n → E (n + 1)) (U : Set (E n)) :
        flux F φ U = ∫ u in U, (bordered (F (φ u)) (partials φ u)).det := by
    simp only [flux, inner_unitNormal_mul_areaElement]

end GeneralizedFlux
