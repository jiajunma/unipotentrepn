import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedList
import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedOrderRows

/-! # Ordinary character distributions of finite order on the doubled groups -/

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

namespace Ordinary

variable (D : LocalData) (χ : Distributions D)

/-- These doubled groups require no additional regularity registrations. -/
def orderList : LocalData :=
  { fullList D χ with regularModels := D.regularModels }

/-- At each admissible simple action the distribution extends the trace
on the left compact-finite tests and has finite order on compact sets. -/
def orderTraces : Prop :=
  ∀ R (r : R ∈ D.principalGroups) A, Admitted R A → A.Simple →
    TraceDistribution (R := R) (classical (χ R r)) A

theorem order_restrict (a : LocalAssumptions (orderList D χ)) (h : orderTraces D χ) :
    LocalAssumptions (onAmbients D) := by
  apply (onAmbients_iff D).mpr
  refine ⟨{ a with
    characterIndependent := fun X e ↦ a.characterIndependent X (.inl e)
    characterAdditive := fun X e ↦ a.characterAdditive X (.inl e) },?_⟩
  intro R r
  exact ⟨independent_of_order (χ R r) (h R r)
    (a.characterIndependent _ (.inr (.actual R r))),automatic_additive R⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
