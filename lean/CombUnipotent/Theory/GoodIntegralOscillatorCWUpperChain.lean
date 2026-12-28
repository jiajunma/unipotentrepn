import CombUnipotent.Theory.GoodIntegralOscillatorCWUpperMap

/-! # The upper filtration inside the actual normalized series -/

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
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

variable (e : ∀ i, Copy P.factors i)

theorem scalar_sum_rank : Rank P.R (seriesAction P.factors) :=
  admissible_sum (π := fun i ↦ ⇑(P.factors.series i).τ)
    (fun i ↦ (ModuleOf.scalar (P.factors.normalized i) (P.factors.natural i) (.inl rfl)).inverse)
    fun i ↦ scalar_rank (P.factors.normalized i)
      (.scalar (P.factors.normalized i) (P.factors.natural i) (.inl rfl))

theorem full_upper :
    Chain (act P.factors) ⊥ (SiegelFrobenius.joint P.factors e).range.topologicalClosure
      (Fintype.card (Cases P.s P.xs)) := by
  have h := injective_chain (upper_module P.family) (series_module P.factors)
    (scalar_sum_rank P) (SiegelFrobenius.joint P.factors e)
    (SiegelFrobenius.compatible P.factors e) (joint_injective P e) (Sharp.upper_chain P)
  rw [Submodule.map_top] at h
  exact h

theorem first_upper (hs : P.s = .Cstar) :
    Chain (SiegelResidual.factor P.factors).τ ⊥
      (SiegelResidual.upper P.factors e).range.topologicalClosure
      (Fintype.card (Cases P.s P.xs)) := by
  have hi := (first_injective P.factors hs).comp (joint_injective P e)
  have h := injective_chain (upper_module P.family) (factor_module P.factors)
    (scalar_rank (chart P.factors) (factor_module P.factors)) (SiegelResidual.upper P.factors e)
    (upper_equivariant P.factors e) hi (Sharp.upper_chain P)
  rw [Submodule.map_top] at h
  exact h

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
