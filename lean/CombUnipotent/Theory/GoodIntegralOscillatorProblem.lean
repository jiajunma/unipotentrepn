import CombUnipotent.Theory.GoodIntegralOscillatorInput

/-! # The compact criterion for a specified pair of covering groups -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open ClassicalGroup
open scoped Classical

/-- A single pair, with the standard characters of the specified covers. -/
structure Problem where
  S : ClassicalGroup
  R : ClassicalGroup
  s : S.CoverData
  r : R.CoverData
  appears : Appearing S.sig R.sig

def Problem.Model (P : Problem) : Prop :=
  ∃ (n : ℕ) (Ω : Oscillator (P.R.G × P.S.G) n),
    Nonempty (DualPair P.R.native.defining P.S.native.defining Ω) ∧
    Normalized Ω P.r.standard.line P.s.standard.line ∧ Criterion Ω

theorem all_models : ClassicalInput ↔ ∀ P : Problem, P.Model :=
  ⟨fun h P ↦ h P.s P.r P.appears,fun h {S R} s r w ↦ h ⟨S,R,s,r,w⟩⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
