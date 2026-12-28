import CombUnipotent.Theory.GoodIntegralOscillatorLadderHarmonic

/-! # The homogeneous coefficient recurrence at a real Cartan element -/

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

/-- The diagonal Cartan element gives a creation operator with coefficients
$2a/(1+a^2)$ and $(a^2-1)/(1+a^2)$ when $a$ is its positive coordinate. -/
structure Step (T : Model n →L[ℂ] Model n) where
  B : Frame n
  s : Fin n → ℝ
  t : Fin n → ℝ
  positive : ∀ i, 0 ≤ s i
  ground : Positive.Nonnegative (Heisenberg.pairing (T (Vacuum.vector n)) (Vacuum.vector n))
  move : ∀ i u, T (up (B.v i) u) =
    (s i : ℂ) • up (B.v i) (T u) + (t i : ℂ) • T (down (B.v i) u)

namespace Step
variable {T : Model n →L[ℂ] Model n} (D : Step T)

abbrev lowerAt (i : Fin n) := down (D.B.v i)

def good (u : Model n) := Harmonic D.B D.t u

theorem descend {u : Model n} (h : D.good u) (i : Fin n) :
    D.good (D.lowerAt i u) :=
  harmonic_down D.B D.t h _

theorem number_image {r : ℕ} {u : Model n} (hu : u ∈ grade n r) (h : D.good u) :
    (4*(r:ℂ)) • T u = ∑ i, (D.s i : ℂ) • up (D.B.v i) (T (D.lowerAt i u)) := by
  rw [← map_smul,← euler D.B hu,map_sum]
  simp only [D.move,sum_add_distrib]
  have hz : ∑ i, (D.t i : ℂ) • T (D.lowerAt i (D.lowerAt i u)) = 0 := by
    have he := congrArg T (show quadratic D.B D.t down u = 0 from h)
    simpa only [quadratic_apply,map_sum,map_smul,map_zero] using he
  simp only [lowerAt] at hz ⊢
  rw [hz,add_zero]

theorem recurrence {r : ℕ} {u : Model n} (hu : u ∈ grade n r) (h : D.good u) (v : Model n) :
    (4*(r:ℂ)) * Heisenberg.pairing (T u) v =
      ∑ i, (D.s i : ℂ) * Heisenberg.pairing (T (D.lowerAt i u)) (D.lowerAt i v) := by
  have he := congrArg (fun w ↦ Heisenberg.pairing w v) (D.number_image hu h)
  simp only [pairing_wave,map_smul,map_sum,inner_smul_right,inner_sum] at he
  simp only [← pairing_wave,adjoint] at he
  exact he

end Step

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
