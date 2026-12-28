import CombUnipotent.Theory.GoodIntegralTowerMaximum

/-! # A single integrable bound for every value of the remaining group variable -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

variable {A S : Stage} {e : ℝ} {n : ℕ} {X : Smooth A} (T : Theta S X n)
    (y v : Model T.l)

theorem uniform_oscillator (he : 0 ≤ e) (hd : e < S.sig.kind.delta)
    (U : Radial A (A.order - e)) :
    ∃ f : A.G → ℝ, Continuous f ∧ Integrable (fun g ↦ f g * U.onGroup g) A.dg ∧
      ∀ h g, ‖osc T y v h g‖ ≤ f g := by
  obtain ⟨_,hv⟩ := propagate T.descent he hd U
  obtain ⟨c,hc,hb⟩ := osc_estimate T y v
  let f := fun g ↦ c * kernel S A 1 g
  have hf : Continuous f := continuous_const.mul
    (((continuous_joint_right _ _ _ _ _).comp A.continuous).rexp)
  have hp (g) : 0 ≤ f g := mul_nonneg hc.le (Real.exp_pos _).le
  have ht (g) : ‖((f g * U.onGroup g : ℝ) : ℂ)‖ = f g * U.onGroup g := by
    rw [Complex.norm_real,Real.norm_of_nonneg]
    exact mul_nonneg (hp g) (U.pos _).le
  have a := hv c hc.le 1 (fun g ↦ ((f g * U.onGroup g : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (hf.mul U.continuous)).aestronglyMeasurable
    (fun g ↦ (ht g).le)
  exact ⟨f,hf,by simpa only [ht] using a.1.norm,
    fun h g ↦ (hb h g).trans (mul_le_mul_of_nonneg_left (kernel_max S A h g) hc.le)⟩

namespace Kernel
variable (L : Kernel A n)

def Envelope (θ : ℝ) : Prop :=
  ∃ P : L.space.H → ℝ, Integrable P L.space.μ ∧ ∀ h a, L.moment θ h a ≤ P a

theorem joint_meas (θ : ℝ) : Measurable (Function.uncurry (L.moment θ)) :=
  (Real.measurable_exp.comp (measurable_const.mul
    (L.space.measurable.comp measurable_snd))).mul L.meas.norm

end Kernel

end BMSZ.Theory.GoodIntegral.TowerBounds
