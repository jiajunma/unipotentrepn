import CombUnipotent.Howe.ProjectionEnvelope
import CombUnipotent.Howe.WeylHalfWeight
import CombUnipotent.AC.NativeLift

/-!
# The vacuum scalar along the compact lift

On either of the prescribed compact covers the defining
motion has the given skew matrix as velocity. This fixes the
derivative of the vacuum line even when it changes sheets.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
variable (d : S.CoverData) {s : Cover (ClassicalLift.Points S) S.space}

theorem lifted_weight (hs : ClassicalCover s) (n : ℤ)
    (sq : ∀ g, s.vacuum g ^ 2 = gradeDet S.space (s.rep g) 1 ^ n)
    (hp : ∀ k : S.native.K, s.rep (ClassicalLift.compactLift d.standard.line k) =
      (S.native.defining.data.rep k.val).val)
    (hc : PolynomialImage.RealMatrix s (ClassicalLift.compactLift d.standard.line))
    (Y : real S.space) (h : S.space.theta Y.val = Y.val) :
    let a : S.space.k := ⟨_,S.space.mem_k.mpr ⟨Y.prop.1,h⟩⟩
    HasDerivAt (fun t ↦ s.vacuum (ClassicalLift.compactLift d.standard.line
      (compact_motion d Y h t))) ((n : ℂ) * LinearMap.trace ℂ _ (S.space.positiveAction a) / 2) 0 := by
  intro a
  have ht : Continuous (compact_motion d Y h) :=
    (GoodOscillator.direction d (toTangent S Y)).cont.subtype_mk _
  exact vacuum_on_curve hs n sq a _
    (by rw [compact_motion_zero,map_one]) (hc.vacuum.comp ht).continuousAt
    (motion_projects d Y h hp hc.real)

theorem defining_velocity (Y : real S.space) (u : Coordinate S.V) :
    HasDerivAt (fun z ↦ u (S.native.defining.data.rep
      (motion d (toTangent S Y) z)).val.toLinearMap) (u Y.val) 0 := by
  let B := ((u.restrictScalars ℝ).comp (matrices S.space).symm.toLinearMap).toContinuousLinearMap
  have he (x) : B (matrices S.space x) = u x := by
    change u ((matrices S.space).symm (matrices S.space x)) = _
    rw [AlgEquiv.symm_apply_apply]
  have h := B.hasFDerivAt.comp_hasDerivAt (0:ℝ) (GoodOscillator.velocity d (toTangent S Y))
  change HasDerivAt (fun t ↦ B (matrices S.space (S.native.defining.data.rep
    (motion d (toTangent S Y) t)).val.toLinearMap)) (B (matrices S.space Y.val)) 0 at h
  rw [he] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    (he (S.native.defining.data.rep (motion d (toTangent S Y) t)).val.toLinearMap).symm)

end BMSZ.Theory.Paper.Howe
