import CombUnipotent.Theory.SiegelVacuumRate

/-! # Continuous averaged matrix coefficients without a preceding representation -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) {k κ : ℕ}
  (h : Appears S.sig A.sig U.sig k κ)

theorem weighted {a : ℝ} (ha : a < margin S R) (x y : Model n) :
    Integrable (fun g ↦ (exp (S.sig.kind.alpha * a * Analysis.mass (S.native.coord g)) : ℂ)
      * coefficients d g x y) S.dg := by
  obtain ⟨p⟩ := control d
  apply ((radial ha).const_mul (p.p x * p.r y)).mono'
  · have h₁ := S.continuous
    have h₂ := (d.ambient.coeff_continuous x y).comp
      (continuous_const (y := (1:R.G)) |>.prodMk (continuous_id (X := S.G)))
    exact (Continuous.mul (by unfold Analysis.mass; fun_prop) h₂).aestronglyMeasurable
  filter_upwards with g
  rw [norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (p.bound g x y) (exp_pos _).le).trans_eq (by ring)

include h

theorem absolute (x y : Model n) :
    Integrable (fun g ↦ coefficients d g x y) S.dg := by
  obtain ⟨p⟩ := control d
  exact ((rate_integrable d h).const_mul (p.p x * p.r y)).mono'
    (p.meas x y).aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ p.bound g x y)

def average (h : Appears S.sig A.sig U.sig k κ) :=
  integratePair (coefficients d) (absolute d h)

theorem formula (x y : Model n) :
    average d h x y = ∫ g, d.ambient.coeff (1,g) x y ∂S.dg := rfl

theorem continuous_average : Continuous (fun z : Model n × Model n ↦ average d h z.1 z.2) := by
  obtain ⟨p⟩ := control d
  apply pairing_continuous _ p.hp p.hr (C := ∫ g, rate S R g ∂S.dg)
  intro x y
  rw [formula]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (absolute d h x y).norm
    ((rate_integrable d h).const_mul (p.p x * p.r y)) (fun g ↦ p.bound g x y)).trans_eq ?_
  rw [integral_const_mul]
  ring

end BMSZ.Theory.SiegelVacuum
