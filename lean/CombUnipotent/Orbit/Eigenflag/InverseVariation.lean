import CombUnipotent.Orbit.Eigenflag.RegularOperator

/-! # First variation of inverse operators and compositions -/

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

/-- Differentiation of an operator inverse at any unit. -/
theorem variation.inverse (h : variation e a L N) (h₀ : IsUnit (L 0))
    (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    variation e a (fun y ↦ Ring.inverse (L y))
      (-(Ring.inverse (L 0) * N * Ring.inverse (L 0))) := by
  obtain ⟨K,hK⟩ := (h.regular.inverse h₀).evaluate hx ha
  have hp := (h.mul hK).sub (variation.const e a 1)
  have he := hp.zero_on hx ((h.regular.unit_near h₀).mono
    (fun _ hy ↦ sub_eq_zero.mpr (Ring.mul_inverse_cancel _ hy)))
  rw [sub_zero] at he
  have hk : K = -(Ring.inverse (L 0) * N * Ring.inverse (L 0)) := by
    apply h₀.mul_left_cancel
    rw [mul_neg,← mul_assoc,← mul_assoc,Ring.mul_inverse_cancel _ h₀,one_mul]
    exact eq_neg_of_add_eq_zero_right he
  rwa [← hk]

theorem inverse_variation (h : variation e a L N) (h₀ : L 0 = 1)
    (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    variation e a (fun y ↦ Ring.inverse (L y)) (-N) := by
  have hu := h.inverse (by rw [h₀]; exact isUnit_one) hx ha
  rwa [h₀,Ring.inverse_one,one_mul,mul_one] at hu

omit [FiniteDimensional ℂ V] in
theorem variation.comp [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
    {L : E → W →ₗ[ℂ] U} {N : W →ₗ[ℂ] U}
    {J : E → V →ₗ[ℂ] W} {K : V →ₗ[ℂ] W}
    (h : variation e a L N) (k : variation e a J K) :
    variation e a (fun y ↦ L y ∘ₗ J y) (N ∘ₗ J 0 + L 0 ∘ₗ K) :=
  h.bilinear k (LinearMap.llcomp ℂ V W U)

end BMSZ.Orbit.Eigenflag
