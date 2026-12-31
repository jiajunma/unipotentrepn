import CombUnipotent.Analysis.NativeRallisSimpleCriterion
import CombUnipotent.Analysis.NativeRallisCriterion

/-! # An equivalent form of the remaining input for JAMS 7.9 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity
open OscillatorChoice.Rallis Family Family.SiegelFactors CW.Images
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Rows s xs q A U R)

open Ordinary.Hecke

theorem support_iff_graphs : Fact (LocalData.CharacterIndependentOn Z.support) ↔ FullGraphs R :=
  Z.support_iff.trans independence_iff_fullGraphs

theorem support_iff_simple_onto : Fact (LocalData.CharacterIndependentOn Z.support) ↔ SimpleOnto R :=
  Z.support_iff.trans independence_iff_simple_onto

theorem of_simple_onto (h : SimpleOnto R) :
    Z.normalizedProblem.Rallis ∧ ∀ hc : s = .Cstar,
      Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) :=
  Z.of_independent (independence_iff_simple_onto.mpr h)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
