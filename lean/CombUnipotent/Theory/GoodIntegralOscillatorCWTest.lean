import CombUnipotent.Theory.GoodIntegralOscillatorCWHowe

/-! # Finite-rank convolution on the actual lower family -/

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

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

namespace LowerFamily

open ClassicalGroup.Family.SiegelFactors

variable (Q : SiegelProblem) (hc : Q.s = .Cstar)
open SiegelResidual (reverse)
open Rallis.Opposite
open SiegelResidual SiegelFrobenius

theorem tested_rank (h : Tests Q hc) (r : Lower Q.xs) : CW.Rank Q.R (action Q hc r) := by
  rcases Q.setup.size.eq_or_lt with hk|hk
  · obtain ⟨e⟩ := SiegelCharacter.lower_line (Z Q hc) hk.symm r
    have : FiniteDimensional ℂ ((Z Q hc).space r) :=
      FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
    intro κ hκ _
    refine ⟨⊤,inferInstance,fun x ↦ ?_⟩
    obtain ⟨v,hv⟩ := (CW.ModuleOf.lift ((Z Q hc).d r) ((Z Q hc).phase r)).accepts κ hκ x
    exact ⟨v,Submodule.mem_top,hv⟩
  exact admissible_of_model ((Z Q hc).d r) ((Z Q hc).phase r)
    (problem Q hc hk r).appears (h hk r)

theorem sum_rank (h : Tests Q hc) : CW.Rank Q.R (CW.lowerAction (Z Q hc)) :=
  StarExact.IntegralTests.admissible_sum (π := fun i ↦ ⇑(action Q hc i))
    (fun i ↦ inverse_compact ((Z Q hc).d i).ambient) fun i ↦ tested_rank Q hc h i

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
