import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedRows

/-! # Independence on admissible modules suffices in all six families -/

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
namespace Ordinary
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hRegularTrace : Fact (LocalData.RegularTraceOn D)]
    (r : characters P.R ∈ D.characters P.R.G)

omit hRegularTrace in
include r in
theorem star (hc : P.s = .Cstar) (h : LowerFamily.Tests P hc) : P.Rallis := by
  let Z := LowerFamily.Z P hc
  have hm := LowerFamily.matched P hc
  have hs := LowerFamily.simple_of_tests P hc h
  obtain ⟨L,⟨B⟩⟩ := Directional.reciprocal_exists (SiegelResidual.chart P.factors)
    (P.factors.natural _).continuous
  let u := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  let e := fun j ↦ Classical.choice
    (SiegelResidual.image P.factors Z B j (SiegelBoundary.lower P hc Z))
  let c := fun j ↦ LowerFamily.finite_dual P hc j h
  let p := fun j ↦ Classical.choice
    (projection P r hc h j B (e (SiegelResidual.reverse j)))
  refine .residual hc Z hm (SiegelResidual.upper P.factors u)
    (SiegelResidual.quotient P.factors Z B c e p)
    ((first_injective P.factors hc).comp (Exact.joint_injective P u))
    (upper_equivariant P.factors u) (onto P Z B e c p r hc hm hs) ?_
    (SiegelResidual.equivariant P.factors Z B c e p)
  rw [Exact.kernel P Z B e c p,Exact.ann_exact P Z B e hc hm u]
  have hd := SiegelResidual.closed_upper P.factors (closed_upper P r) _
    (upper_equivariant P.factors u)
  exact le_antisymm (Submodule.topologicalClosure_minimal _ le_rfl hd)
    (Submodule.le_topologicalClosure _)

omit hRegularTrace in
include r in
theorem comparison (h : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  by_cases hc : P.s = .Cstar
  · exact star P r hc (h hc)
  exact direct P r hc

theorem comparison_of_independent (h : (characters P.R).Independent)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have : Fact (LocalData.CharacterIndependentOn (support {P.R})) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact h)
  exact comparison P (D := support {P.R}) (support_characters _ rfl) t

theorem closed_upper_of_independent (h : (characters P.R).Independent) :
    ClosedSum P.factors := by
  have : Fact (LocalData.CharacterIndependentOn (support {P.R})) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact h)
  exact closed_upper P (D := support {P.R}) (support_characters _ rfl)

theorem comparison_of_families (h : finiteFamilies D P.R)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  comparison_of_independent P (independent_of_families h) t

theorem closed_upper_of_families (h : finiteFamilies D P.R) :
    ClosedSum P.factors :=
  closed_upper_of_independent P (independent_of_families h)

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
