import CombUnipotent.Theory.GoodOscillatorHarishChandra
import CombUnipotent.Theory.LocalRows

/-! # The Schwartz pairing and a Lie realization at one stage -/

noncomputable section
namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Analysis.SectionTen.InductionStep

attribute [local instance] Two.model_poly

theorem separates (l : ℕ) : SeparatingDual ℂ (Model l) := by
  constructor
  intro u hu
  by_contra! h
  apply hu
  apply pairing_eq
  intro v
  rw [← pairCLM_apply,← pairCLM_apply,h,map_zero]

abbrev ModelAt (S : Stage) := Realization S.toClassicalGroup S.dirs

end BMSZ.Theory.GoodOscillator
