import CombUnipotent.Howe.ScalarProblems
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryLower
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryRows
import CombUnipotent.Theory.GoodIntegralOscillatorChoices

/-! # The actual scalar tests on the upper and quaternionic lower families -/

namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Construction
open BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Theory.GoodOscillator BMSZ.Theory.GoodIntegral
open OscillatorChoice OscillatorChoice.SignatureData OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
open scoped Classical

/-- The picked coordinates in a simultaneous raw diagram suffice for every upper member. -/
theorem actual_upper {L : Stages} (i : Actual.Index L) (z : SignatureData.Raw (program L i.p i.hd)) :
  ∀ k, (z.problem k).Model := by
  let a : OscillatorChoice.Input L i.p i.hd :=
    ⟨_, _, z.ordinary (fun k ↦ (z.problem k).scalar_ordinary), selected_eq _⟩
  let P := program L i.p i.hd
  let f : Actual.Flag i :=
    ⟨a, picked P, a.Z.family.coordinates (picked P) P.setup P.member⟩
  intro k
  exact OrdinaryFlag.model f.problem k (z.problem k).appears

/-- The strict size condition excludes the terminal member of size two. -/
theorem actual_lower (Q : SiegelProblem) (hc : Q.s = .Cstar) :
  LowerFamily.Tests Q hc := by
  by_cases h : Q.xs.sum = 2
  · exact LowerFamily.empty Q hc h
  · exact Actual.lower_of_ordinary Q hc (fun hk j ↦
      (LowerFamily.problem Q hc hk j).scalar_ordinary)

end BMSZ.Theory.Paper.Howe
