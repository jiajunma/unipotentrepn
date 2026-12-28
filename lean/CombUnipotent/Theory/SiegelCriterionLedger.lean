import CombUnipotent.Theory.SiegelCriterionModels

/-! # Deleting every Rallis comparison from the external ledger -/

noncomputable section

namespace BMSZ.Theory.SiegelCriterion
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius

variable (D : LocalData)

/-- All registrations other than the comparisons in Lemma 7.9 are retained. -/
def empty : LocalData := {D with siegel := ∅}

def checked : LocalData := {D with siegel := {P | Models P}}

theorem no_requests : (empty D).siegel = ∅ := rfl

theorem checked_mem (P : SiegelProblem) : P ∈ (checked D).siegel ↔ Models P := Iff.rfl

theorem restore [h : LocalAssumptions (empty D)] (models : ∀ P ∈ D.siegel, Models P) :
    LocalAssumptions D := by
  refine {h with rallis := ?_}
  intro P hP
  exact (models P hP).rallis

/-- This instance can be installed locally when the ledger is built
directly from the available models. It is never searched for globally. -/
theorem assumptions [h : LocalAssumptions (empty D)] : LocalAssumptions (checked D) := by
  refine {h with rallis := ?_}
  intro P hP
  exact ((checked_mem D P).mp hP).rallis

end BMSZ.Theory.SiegelCriterion
