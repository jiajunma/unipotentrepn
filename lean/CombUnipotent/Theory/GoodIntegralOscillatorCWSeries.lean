import CombUnipotent.Theory.GoodIntegralOscillatorCWProject
import CombUnipotent.Theory.SiegelLengthOnGroup

/-! # Closed maps and projections for a single doubled space -/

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

include m r

include h in
theorem coordinates : SiegelLength.Coordinate P :=
  fun _ i ↦ images m r (series_module P.factors)
    (.scalar (P.factors.normalized i) (P.factors.natural i) (.inl rfl)) (h i)
    (SiegelLength.project P.factors i) (fun _ _ ↦ rfl)

include h in
theorem upper : ClosedSum P.factors :=
  Images.target m r (upper_module P.family) (series_module P.factors)
    (SiegelLength.product P (coordinates P m r h) h)

variable (Z : P.family.Residue (Lower P.xs)) (hz : SiegelResidual.Simple Z)

include hz

theorem lower_bound : AtMost (lowerAction Z) (Fintype.card (Lower P.xs)) := by
  have t := sum_bound m r (fun j ↦ residual (Z.d j).ambient)
    (fun j ↦ .lift (Z.d j) (Z.phase j)) (fun _ ↦ 1)
    (fun j ↦ irreducible_bound (.lift (Z.d j) (Z.phase j)) (hz j))
  simpa only [lowerAction,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using t

theorem lower (L : Sections P.R) (hb : Nonempty (Dual P.factors L)) :
    ClosedLower Z L := by
  obtain ⟨b⟩ := hb
  intro j
  have g := ModuleOf.lift (Z.d j) (Z.phase j)
  exact Images.source m r g (dual_module P.factors b) (irreducible_bound g (hz j))

include h in
theorem relation :
    Relation.ClosedProjections (SiegelResidual.factor P.factors).τ Z.action :=
  projections m r (factor_module P.factors) (lower_module Z)
    (h (first P.s)) (lower_bound P m r Z hz)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
