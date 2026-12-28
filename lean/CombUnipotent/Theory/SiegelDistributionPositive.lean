import CombUnipotent.Theory.SiegelDistributionVertical

/-! # Positivity removes the undetermined phase on the Levi -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open Heisenberg.Siegel
variable {n : ℕ} (E : Canonical n) (hb : ∀ v, E.b v = 0)

variable (hc : ∀ v, E.c v = 0)

include hc in
theorem model_linear (u : Model n) (x : Coord n) : (model E hb).op u x =
    HalfDensity.scalar (position E hb) * u ((position E hb).symm x) := by
  rw [model_formula]
  have he : (-E.lower (position E hb)) x = 0 := by
    change -(E.c _) = 0
    rw [hc,neg_zero]
  simp only [quadratic,he,zero_dot,zero_mul,chi_zero,one_mul]

include hc in
theorem positive : (model E hb).Positive := by
  let u := (model E hb).op (Vacuum.vector n)
  let v := Vacuum.vector n
  have hint : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) :=
    (u.memLp 2 (by norm_num) volume).norm.integrable_mul
      (v.memLp 2 (by norm_num) volume).norm
  have hz : 0 < ‖u 0‖ := by
    change 0 < ‖(model E hb).op (Vacuum.vector n) 0‖
    rw [model_zero,norm_mul]
    exact mul_pos (norm_pos_iff.mpr (HalfDensity.scalar_ne _)) (gaussian_positive _)
  refine ⟨_,integral_pos_of_integrable_nonneg_ne_zero (u.continuous.norm.mul v.continuous.norm)
    hint (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (x := 0)
      (mul_pos hz (gaussian_positive 0)).ne',?_⟩
  rw [← integral_complex_ofReal,Implementer.value,Heisenberg.pairing]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (model E hb).op (Vacuum.vector n) x * star (Vacuum.vector n x) =
    ((‖(model E hb).op (Vacuum.vector n) x‖ * ‖Vacuum.vector n x‖ : ℝ) : ℂ)
  rw [model_linear E hb hc,norm_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    HalfDensity.scalar,Complex.norm_of_nonneg (Real.sqrt_nonneg _),← gaussian_abs,
    ← gaussian_abs,Vacuum.vector_apply x,Complex.star_def,Complex.conj_ofReal]

variable (T : Implementer n)

include hc in
theorem positive_zero (h : E.Implements T) (hp : T.Positive) (v : Model n) :
    T.op v 0 = HalfDensity.scalar (position E hb) * v 0 := by
  rw [T.unique_pos (model E hb) h hp (positive E hb hc),model_zero]

include hc in
theorem phase_zero (h : E.Implements T) (v : Model n) :
    T.op v 0 = T.value / ‖T.value‖ * HalfDensity.scalar (position E hb) * v 0 := by
  obtain ⟨z,hz,he⟩ := T.projective (model E hb) h
  have hp := positive E hb hc
  have hn := (model E hb).value_nonzero hp
  rw [he,smul_apply,smul_eq_mul,model_zero,T.value_smul _ he,norm_mul,hz,one_mul,
    ← (model E hb).val_norm hp,mul_div_cancel_right₀ _ hn,mul_assoc]

end BMSZ.Theory.SiegelDistribution
