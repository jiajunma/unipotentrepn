import CombUnipotent.Howe.RadialReal
import CombUnipotent.Howe.Polarize

/-!
# Radial moments of complex-valued real-linear forms

The coefficient in the even moment formula depends only on the real
parameter space, the integration radius and the degree. The same
coefficient works on the whole complexification of the real dual.
-/

noncomputable section
namespace BMSZ.Howe.Radial
open MeasureTheory Module

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A] (r : ℝ)

theorem even (hr : 0 < r) (n : ℕ) :
    ∃ c : ℂ, ∀ L : A →ₗ[ℝ] ℂ,
      (∫ x : Ball A r, L x.val ^ (2*n) ∂measure A r) =
        c * (∫ x : Ball A r, L x.val ^ 2 ∂measure A r) ^ n := by
  have := finite A r
  obtain ⟨c, h⟩ := real_coefficients (A := A) r hr n
  refine ⟨c, fun L ↦ ?_⟩
  let a := Complex.reLm.comp L
  let b := Complex.imLm.comp L
  have ha : Continuous fun x : Ball A r ↦ (a x.val : ℂ) :=
    Complex.continuous_ofReal.comp (a.continuous_of_finiteDimensional.comp continuous_subtypeVal)
  have hb : Continuous fun x : Ball A r ↦ (b x.val : ℂ) :=
    Complex.continuous_ofReal.comp (b.continuous_of_finiteDimensional.comp continuous_subtypeVal)
  have he (t : ℝ) (x : Ball A r) : ((a + t • b) x.val : ℂ) =
      (a x.val : ℂ) + (t : ℂ) * (b x.val : ℂ) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hv (x : Ball A r) : (a x.val : ℂ) + Complex.I * (b x.val : ℂ) = L x.val := by
    rw [mul_comm]
    exact Complex.re_add_im _
  have hh := complexify (measure A r) ha hb n c
    (fun t ↦ by simpa only [he] using h (a + t • b)) Complex.I
  simpa only [hv] using hh

theorem odd (L : A →ₗ[ℝ] ℂ) {d : ℕ} (hd : Odd d) :
    (∫ x : Ball A r, L x.val ^ d ∂measure A r) = 0 := by
  have h := rotate r (LinearIsometryEquiv.neg ℝ : A ≃ₗᵢ[ℝ] A) (fun x ↦ L x ^ d)
  simp only [LinearIsometryEquiv.coe_neg, map_neg, hd.neg_pow, integral_neg] at h
  exact neg_eq_self.mp h

end BMSZ.Howe.Radial
