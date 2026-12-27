import CombUnipotent.Analysis.MatrixHaar

/-! # Exponential absolute estimates and their uniform tails -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis MeasureTheory
open scoped Classical

variable {G E U : Type} [MeasurableSpace G] {dg : Measure G}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    {t : G → ℝ} {η : ℝ} {B : G → Pairing E U}

/-- One pair of continuous seminorms controls the weighted absolute
integrals on both full spaces. -/
structure Estimate (dg : Measure G) (t : G → ℝ) (η : ℝ) (B : G → Pairing E U) where
  p : Seminorm ℂ E
  q : Seminorm ℂ U
  c : ℝ
  left : Continuous p
  right : Continuous q
  pos : 0 < c
  integrable : ∀ x y, Integrable (fun g ↦ Real.exp (η * t g) * ‖B g x y‖) dg
  bound : ∀ x y, (∫ g, Real.exp (η * t g) * ‖B g x y‖ ∂dg) ≤ c * p x * q y

namespace Estimate
variable (H : Estimate dg t η B)

theorem tail (hm : Measurable t) (hη : 0 ≤ η) (x : E) (y : U) (R : ℝ) :
    (∫ g in {g | R ≤ t g}, ‖B g x y‖ ∂dg) ≤ Real.exp (-η * R) * (H.c * H.p x * H.q y) := by
  let s := {g | R ≤ t g}
  let f := fun g ↦ Real.exp (η * t g) * ‖B g x y‖
  have hc := (Real.exp_pos (-η * R)).le
  have ht (g) (hg : g ∈ s) : ‖B g x y‖ ≤ Real.exp (-η * R) * f g := by
    unfold f
    rw [← mul_assoc,← Real.exp_add]
    have hh : 1 ≤ Real.exp (-η * R + η * t g) :=
      Real.one_le_exp_iff.mpr (by
        rw [neg_mul,neg_add_eq_sub]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hg hη))
    exact le_mul_of_one_le_left (norm_nonneg _) hh
  have hh := (H.integrable x y).const_mul (Real.exp (-η * R))
  have hp : 0 ≤ᵐ[dg] fun g ↦ Real.exp (-η * R) * f g :=
    Filter.Eventually.of_forall fun g ↦
      mul_nonneg hc (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun g ↦ norm_nonneg (B g x y)))
    hh.integrableOn (ae_restrict_of_forall_mem (measurableSet_le measurable_const hm) ht)
  refine (h.trans (setIntegral_le_integral hh hp)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (H.bound x y) hc

end Estimate

end BMSZ.Theory.GoodAbsolute
