import CombUnipotent.Theory.GoodIntegralOscillatorCWFiniteFamilies

/-! # One registry for any specified set of doubled groups -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

variable (S : Set ClassicalGroup)

theorem support_of_families {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
    [hRegularTrace : Fact (LocalData.RegularTraceOn D)]
    (h : ∀ R ∈ S, finiteFamilies D R) : Fact (LocalData.CharacterIndependentOn (support S)) :=
  (support_iff S).mpr fun R hR ↦
    independent_of_families (ambient_multiplicity R) (h R hR)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
