import CombUnipotent.Theory.MixedBoundProjectedVariety

/-! # The finite coordinate ring of the graded support -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V) (n : ℕ)


def equations : Ideal (MvPolynomial (Fin r) ℂ) where
  toAddSubmonoid := (on_coordinates B I a).ker.toAddSubmonoid
  smul_mem' := by
    intro p q hq
    change observed B I (rename a (p*q)) = 0
    change observed B I (rename a q) = 0 at hq
    rw [map_mul,observed_mul,hq,map_zero]

theorem equations_iff (p : MvPolynomial (Fin r) ℂ) :
    p ∈ equations B I a ↔ observed B I (rename a p) = 0 := Iff.rfl

theorem restriction (y : Coordinate B.V → ℂ) (h : y ∈ zeroes B I) :
    y ∘ a ∈ zeroLocus ℂ (equations B I a) := by
  apply mem_zeroLocus_iff.mpr
  intro p hp
  rw [aeval_eq_eval,← eval_rename]
  exact h _ ((equations_iff B I a p).mp hp)

end BMSZ.Theory.MixedBound
