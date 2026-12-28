import CombUnipotent.Theory.GoodIntegralOscillatorLadder

/-! # Adjoints of the two real ladder operators -/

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


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

theorem position_adj (v : Coord n) (u w : Model n) :
    Heisenberg.pairing (position v u) w + Heisenberg.pairing u (position v w) = 0 := by
  have h := HasDerivAt.inner ℂ (position_strong v w 0) (position_strong v u 0)
  simp only [unitaryRho_wave,← pairing_wave,rho_unitary,qline_zero,rho_one] at h
  exact h.unique (hasDerivAt_const _ _)

theorem momentum_adj (v : Coord n) (u w : Model n) :
    Heisenberg.pairing (momentum v u) w + Heisenberg.pairing u (momentum v w) = 0 := by
  have h := HasDerivAt.inner ℂ (momentum_strong v w 0) (momentum_strong v u 0)
  simp only [unitaryRho_wave,← pairing_wave,rho_unitary,pline_zero,rho_one] at h
  exact h.unique (hasDerivAt_const _ _)

theorem adjoint (v : Coord n) (u w : Model n) :
    Heisenberg.pairing (up v u) w = Heisenberg.pairing u (down v w) := by
  have hp := position_adj v u w
  have hm := momentum_adj v u w
  simp only [up_eq,down_eq,pairing_wave,map_add,map_neg,map_smul,map_sub,inner_neg_right,
    inner_add_right,inner_sub_left,inner_smul_right,inner_smul_left,Complex.conj_I] at *
  linear_combination -hp - I * hm

theorem mirror (u w : Model n) :
    conj (Heisenberg.pairing u w) = Heisenberg.pairing w u := by
  rw [pairing_wave,pairing_wave,inner_conj_symm]

theorem adjoint_down (v : Coord n) (u w : Model n) :
    Heisenberg.pairing (down v u) w = Heisenberg.pairing u (up v w) := by
  rw [← mirror,← adjoint,mirror]

theorem separates {u : Model n} (h : Heisenberg.pairing u u = 0) : u = 0 := by
  have hz : wave u = 0 := inner_self_eq_zero.mp (by rwa [← pairing_wave])
  exact wave_injective (show wave u = wave (0 : Model n) from hz.trans (map_zero _).symm)

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
