import CombUnipotent.Howe.GeneratedLength
import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Theory.GoodIntegralOscillatorPhases

/-! # Series for the original phased ambient quotient -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open BMSZ BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open BMSZ.Howe.SmoothTower
open BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Theory.GoodIntegral BMSZ.Theory.WavefrontRow.Incidence
open BMSZ.Analysis.Symplectic BMSZ.Analysis.Heisenberg BMSZ.Analysis.QuotientDual
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_t2 StarExact.full_smul
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis (residual)

/-- Every phased diagram has a series in the category it generates. -/
theorem ambient_length {S A U R : ClassicalGroup} {l m n : ℕ}
    (d : ClassicalGroup.Diagram S A U R l m n) (p : d.Phases) :
  GoodCoinvariant.Length (category R) (Germs.action (residual d.ambient)) := by
  let a := d.scalar_casselmanWallach (OscillatorChoice.standard p)
  exact Object.length_of_chains (R := R) (X := Germs.action (residual d.ambient))
    (.base _ (.lift d p)) a.chains.1 a.chains.2

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
