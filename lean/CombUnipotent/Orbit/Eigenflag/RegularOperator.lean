import CombUnipotent.Orbit.Eigenflag.RegularMatrix

/-! # Regularity of inversion near an invertible endomorphism -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

variable {H : E → V} {z : V}

variable [FiniteDimensional ℂ V] {L : E → Module.End ℂ V} {N : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem regular_vector.entries (h : regular_vector e L)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Basis ι ℂ V) (i j : ι) :
    regular e (fun y ↦ LinearMap.toMatrix d d (L y) i j) := by
  simp only [LinearMap.toMatrix_apply]
  exact h (d.coord i ∘ₗ LinearMap.applyₗ (d j))

theorem regular_vector.determinant (h : regular_vector e L) :
    regular e (fun y ↦ LinearMap.det (L y)) := by
  simpa only [LinearMap.det_toMatrix] using
    regular.det (M := fun y ↦ LinearMap.toMatrix _ _ (L y)) (h.entries (Module.finBasis ℂ V))

theorem regular_vector.unit_near (h : regular_vector e L) (h₀ : IsUnit (L 0)) :
    near_zero e (fun y ↦ IsUnit (L y)) := by
  simp only [LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h₀ ⊢
  exact h.determinant.nonzero h₀

theorem regular_vector.inverse (h : regular_vector e L) (h₀ : IsUnit (L 0)) :
    regular_vector e (fun y ↦ Ring.inverse (L y)) := by
  let d := Module.finBasis ℂ V
  let u := LinearMap.toMatrixAlgEquiv d
  have hm : ∀ i j, regular e (fun y ↦ u (L y) i j) := h.entries d
  have hu : (u (L 0)).det ≠ 0 := by
    change (LinearMap.toMatrix d d (L 0)).det ≠ 0
    rw [LinearMap.det_toMatrix,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det]
    exact h₀
  have hk := regular_vector.matrix_inverse (M := fun y ↦ u (L y)) hm hu
  apply (hk.map u.symm.toLinearMap).congr
  refine (h.unit_near h₀).mono (fun y hy ↦ ?_)
  have hi : (u (L y))⁻¹ = u (Ring.inverse (L y)) :=
    Matrix.inv_eq_left_inv (by rw [← map_mul,Ring.inverse_mul_cancel _ hy,map_one])
  rw [hi]
  exact u.symm_apply_apply _

end BMSZ.Orbit.Eigenflag
