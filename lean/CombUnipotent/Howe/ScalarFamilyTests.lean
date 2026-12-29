import CombUnipotent.Howe.ScalarFamilies

/-! # The scalar comparison on the actual union -/

namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Construction
open BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Theory.GoodOscillator BMSZ.Theory.GoodIntegral
open OscillatorChoice OscillatorChoice.SignatureData OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
open scoped Classical

/-- The model criterion on initial members and lower members of Cstar flags. -/
theorem actual_tests {L : Stages} (z : ∀ i : Actual.Index L, SignatureData.Raw (program L i.p i.hd))
    (F : Actual.Choices L) (P : OscillatorChoice.Rallis.Problem)
    (h : (∃ i k, (z i).problem k = P) ∨
      ∃ (i : Actual.Index L) (e : (F i).problem.s = .Cstar)
        (a : 2 < (F i).problem.xs.sum) (r : Lower (F i).problem.xs),
        LowerFamily.problem (F i).problem e a r = P) :
  P.Model := by
  rcases h with ⟨i, k, rfl⟩ | ⟨i, e, a, r, rfl⟩
  · exact BMSZ.Theory.Paper.Howe.actual_upper i (z i) k
  · exact BMSZ.Theory.Paper.Howe.actual_lower (F i).problem e a r

end BMSZ.Theory.Paper.Howe
