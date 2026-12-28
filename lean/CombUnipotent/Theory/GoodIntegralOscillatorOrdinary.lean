import CombUnipotent.Theory.GoodIntegralOscillatorProblem

/-! # Ordinary Howe finiteness at one normalized pair -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

/-- Only the standard full theta finiteness and Howe uniqueness assertions.
The cover characters and both groups are the prescribed ones. -/
def Problem.Ordinary (P : Problem) : Prop :=
  ∀ (n : ℕ) (Ω : Oscillator (P.R.G × P.S.G) n),
    DualPair P.R.native.defining P.S.native.defining Ω →
    Normalized Ω P.r.standard.line P.s.standard.line → FiniteHowe Ω

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
