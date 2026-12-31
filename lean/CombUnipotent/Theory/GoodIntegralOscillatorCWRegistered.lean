import CombUnipotent.Theory.GoodIntegralOscillatorCWFromClassical
import CombUnipotent.Theory.GoodIntegralOscillatorLadderLower

/-! # The residual Howe tests on the actual ambient diagrams -/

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

theorem actual_howe {A U S : ClassicalGroup} {l q n : ℕ}
    (d : ClassicalGroup.Diagram S A U R l q n) (e : d.Phases) :
    FiniteHowe d.ambient := by
  let W := ambient d e
  have h := ambient_fields (R := R) (OrdinaryPair.restricted W) ⟨A,U,S,l,q,n,d,e,rfl⟩
  exact OrdinaryPair.sufficient W h.1 h.2

theorem lower_tests (hc : P.s = .Cstar) :
    LowerFamily.Tests P hc := by
  let Z := LowerFamily.Z P hc
  exact LowerFamily.tests_of_ordinary P hc fun _ i ↦ actual_howe (Z.d i) (Z.phase i)

theorem of_characters (r : characters P.R ∈ D.characters P.R.G)
    (h : SiegelLength.Bounds P) : P.Rallis :=
  rallis P r h (lower_tests P)

variable [hRegularTrace : Fact (LocalData.RegularTraceOn D)]

theorem of_ordinary (χ : Distribution P.R)
    (j : (classical χ).space ∈ D.characters P.R.G)
    (g : ∀ A, Object P.R A → model χ A ∈ D.regularModels)
    (h : SiegelLength.Bounds P) : P.Rallis :=
  ordinary_rallis P χ j g h (lower_tests P)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
