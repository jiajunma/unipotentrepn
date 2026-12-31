import CombUnipotent.Analysis.NativeRallisNonzero
import CombUnipotent.Analysis.NativeRallisSupport

/-! # The character input on the one doubled group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity
open OscillatorChoice.Rallis Family Family.SiegelFactors CW.Images
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Rows s xs q A U R)

/-- Pairwise equivalence is the only remaining character question here. -/
theorem support_iff_distinct :
    Fact (LocalData.CharacterIndependentOn Z.support) ↔ Ordinary.Hecke.Distinct R := by
  rw [Z.support_iff,Ordinary.Hecke.independence_iff_distinct]

theorem of_distinct (hd : Ordinary.Hecke.Distinct R) :
    Z.normalizedProblem.Rallis ∧ ∀ hc : s = .Cstar,
      Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) :=
  Z.of_independent (Ordinary.Hecke.independence_iff_distinct.mpr hd)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
