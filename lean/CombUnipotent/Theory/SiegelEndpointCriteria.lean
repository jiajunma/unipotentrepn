import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis

/-! # Two independent criteria for the quaternionic endpoint -/

noncomputable section

namespace BMSZ.Theory.SiegelEndpoint
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open ClassicalGroup.Family

def endpoint (P : SiegelProblem) : Prop := P.s = .Cstar ∧ P.xs.sum = 2

/-- At size two either compact-finite models or the closed sum property
for the given scalar series suffices. -/
def EndpointData (P : SiegelProblem) : Prop :=
  Nonempty (SiegelFourier.HC P) ∨ SiegelFrobenius.ClosedSum P.factors

def verified (P : SiegelProblem) : Prop := endpoint P ∧ EndpointData P

theorem verified.rallis {P : SiegelProblem} (h : verified P) : P.Rallis := by
  rcases h with ⟨⟨hc,hk⟩,h⟩
  rcases h with H|a
  · exact (Classical.choice H).rallis hc hk
  exact GoodIntegral.OscillatorChoice.Rallis.Circle.rallis P hc hk a

end BMSZ.Theory.SiegelEndpoint
