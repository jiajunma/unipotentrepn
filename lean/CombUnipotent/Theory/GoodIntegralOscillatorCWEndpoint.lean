import CombUnipotent.Theory.GoodIntegralOscillatorCWRegistered

/-! # Closed upper sum at the quaternionic endpoint -/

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
open SiegelFrobenius SiegelResidual
open Family.SiegelFactors
variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (P : SiegelProblem)
  (m : LiftMultiplicity P.R) (r : characters P.R ∈ D.characters P.R.G)
  (h : SiegelLength.Bounds P)

theorem upper_of_characters
    (r : characters P.R ∈ D.characters P.R.G) (h : SiegelLength.Bounds P) :
    ClosedSum P.factors :=
  upper P (ambient_multiplicity P.R) r h

theorem upper_star
    (r : characters P.R ∈ D.characters P.R.G) (hc : P.s = .Cstar) :
    ClosedSum P.factors :=
  upper_of_characters P r (Tube.complete_bounds P hc)

theorem upper_ordinary_star [hRegularTrace : Fact (LocalData.RegularTraceOn D)] (χ : Distribution P.R)
    (j : (classical χ).space ∈ D.characters P.R.G)
    (g : ∀ A, Object P.R A → model χ A ∈ D.regularModels) (hc : P.s = .Cstar) :
    ClosedSum P.factors := by
  have := from_classical χ j g
  exact upper_star P (D := withTests D P.R) (.inr (.actual P.R rfl)) hc

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
