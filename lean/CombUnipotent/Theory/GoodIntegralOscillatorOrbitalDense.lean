import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalFormula
import CombUnipotent.Theory.SiegelDistributionInvariant
import CombUnipotent.Analysis.IntegralFockVacuum

/-! # A dense class of Schwartz vectors with positive Schwartz majorants -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
variable {n : ℕ}

def dominated (n : ℕ) : Submodule ℂ (Model n) where
  carrier := {u | ∃ (w : Coord n → ℝ) (v : Model n), ∀ x, v x = w x ∧ ‖u x‖ ≤ w x}
  zero_mem' := ⟨fun _ ↦ 0,0,fun x ↦ by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨w,v,hv⟩ ⟨s,t,ht⟩
    refine ⟨w+s,v+t,fun x ↦ ?_⟩
    change v x+t x = ((w x+s x : ℝ) : ℂ) ∧ ‖u₁ x+u₂ x‖ ≤ w x+s x
    rw [(hv x).1,(ht x).1,Complex.ofReal_add]
    exact ⟨rfl,(norm_add_le _ _).trans (add_le_add (hv x).2 (ht x).2)⟩
  smul_mem' := by
    rintro z u ⟨w,v,hv⟩
    refine ⟨fun x ↦ ‖z‖*w x,(‖z‖ : ℂ) • v,fun x ↦ ?_⟩
    change (‖z‖ : ℂ)*v x = ((‖z‖*w x : ℝ) : ℂ) ∧ ‖z*u x‖ ≤ ‖z‖*w x
    rw [(hv x).1,Complex.ofReal_mul,norm_mul]
    exact ⟨rfl,mul_le_mul_of_nonneg_left (hv x).2 (norm_nonneg _)⟩

theorem vacuum_dominated : Vacuum.vector n ∈ dominated n := by
  refine ⟨SiegelVacuum.test n,SiegelVacuum.vector n,fun x ↦ ⟨rfl,?_⟩⟩
  rw [← SiegelVacuum.vector_eq]
  exact (Complex.norm_of_nonneg (SiegelVacuum.test_positive x).le).le

theorem momentum_dominated (t : Coord n) (u : Model n) (h : u ∈ dominated n) :
    momentum t u ∈ dominated n := by
  obtain ⟨w,v,hv⟩ := h
  refine ⟨fun x ↦ (1+(Real.sqrt 2 * |dot t x|)^2)*w x,
    v - momentum t (momentum t v),fun x ↦ ?_⟩
  change v x - momentum t (momentum t v) x = _ ∧ _
  constructor
  · simp only [momentum_apply,(hv x).1,mul_pow,sq_abs]
    push_cast
    linear_combination -(Real.sqrt 2 : ℂ)^2 * (dot t x : ℂ)^2 *
      (w x : ℂ) * Complex.I_sq
  rw [momentum_apply,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Complex.norm_real,Real.norm_eq_abs,
    ← mul_assoc]
  apply mul_le_mul _ (hv x).2 (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg (Real.sqrt 2 * |dot t x| - 1/2)]

theorem dense (n : ℕ) : Dense (dominated n : Set (Model n)) :=
  Moment.Fock.Packets.dense vacuum_dominated momentum_dominated

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
