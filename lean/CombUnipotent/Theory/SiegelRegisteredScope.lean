import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis

/-! # Adding only the proved endpoint comparisons to a local ledger -/

noncomputable section

namespace BMSZ.Theory.SiegelRegistered
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open ClassicalGroup.Family
variable (D : LocalData)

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

/-- Add verified comparisons to a chosen set of ordinary degenerate series. -/
def close : LocalData := {D with siegel := D.siegel ∪ {P | verified P}}

/-- Remove every rank-one C* problem from the requested assumptions. -/
def trim : LocalData := {D with siegel := D.siegel \ {P | endpoint P}}

theorem close_mem (P : SiegelProblem) :
    P ∈ (close D).siegel ↔ P ∈ D.siegel ∨ verified P := Iff.rfl

theorem trim_mem (P : SiegelProblem) :
    P ∈ (trim D).siegel ↔ P ∈ D.siegel ∧ ¬ endpoint P := Iff.rfl

theorem extended [h : LocalAssumptions D] : LocalAssumptions (close D) := by
  refine {h with rallis := ?_}
  intro P hP
  rcases (close_mem D P).mp hP with hp|hp
  · exact LocalAssumptions.rallis P hp
  exact hp.rallis

theorem restore [h : LocalAssumptions (trim D)]
    (models : ∀ P ∈ D.siegel, endpoint P → Nonempty (SiegelFourier.HC P)) :
    LocalAssumptions D := by
  refine {h with rallis := ?_}
  intro P hP
  by_cases e : endpoint P
  · exact verified.rallis ⟨e,.inl (models P hP e)⟩
  exact LocalAssumptions.rallis P ((trim_mem D P).mpr ⟨hP,e⟩)

end BMSZ.Theory.SiegelRegistered
