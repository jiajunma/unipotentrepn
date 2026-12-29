import CombUnipotent.Orbit.Eigenflag.ChartSeparation
import CombUnipotent.Orbit.Eigenflag.InverseVariation
import CombUnipotent.Orbit.Eigenflag.PositivePlane

/-! # The Cayley isometry of a complex bilinear form -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

/-- An invertible operator together with its ring inverse. -/
def unit_equiv (h : IsUnit A) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap A (Ring.inverse A) (Ring.mul_inverse_cancel _ h)
    (Ring.inverse_mul_cancel _ h)

/-- Rational Cayley transform. We use it only where the
denominator is a unit. -/
def cayley (D : Module.End ℂ V) : Module.End ℂ V :=
  (1+D) * Ring.inverse (1-D)

omit [FiniteDimensional ℂ V] in
theorem cayley_zero : cayley (0 : Module.End ℂ V) = 1 := by
  rw [cayley,add_zero,sub_zero,Ring.inverse_one,mul_one]

omit [FiniteDimensional ℂ V] in
theorem cayley_pairing (hd : D ∈ C.g) (x y : V) :
    C.B ((1+D) x) ((1+D) y) = C.B ((1-D) x) ((1-D) y) := by
  have hx : C.B (D x) y = - C.B x (D y) := eq_neg_of_add_eq_zero_left (hd x y)
  simp only [LinearMap.add_apply,LinearMap.sub_apply,one_apply_eq_self,map_add,map_sub,hx]
  ring

omit [FiniteDimensional ℂ V] in
theorem cayley_form (hd : D ∈ C.g) (h : IsUnit (1-D)) (x y : V) :
    C.B (cayley D x) (cayley D y) = C.B x y := by
  let g := Ring.inverse (1-D)
  have he (v : V) : (1-D) (g v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) v
  exact (cayley_pairing hd (g x) (g y)).trans (by rw [he,he])

theorem cayley_unit (hd : D ∈ C.g) (h : IsUnit (1-D)) : IsUnit (cayley D) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot,ker_eq_bot]
  intro x y hxy
  apply C.form_ext_right
  intro z
  rw [← cayley_form hd h z x,← cayley_form hd h z y,hxy]

end BMSZ.Orbit.Eigenflag
