import CombUnipotent.Howe.WeylVacuumTrace
import CombUnipotent.Howe.RealCompactLift

/-!
# The real compact motion has the quadratic vacuum derivative

The scalar on the given vacuum is fixed by the actual compact
agreement, on the given sheet. Compute it before extending to a
dense domain of polynomial vectors.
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
variable (P : SchrödingerPair S A)

theorem eigen_derives (B : Line P.model.basis) (c : ℝ → ℂ) (d : ℂ)
    (hc : HasDerivAt c d 0)
    (he : ∀ t, (B.move t).op (Analysis.Vacuum.vector P.dim) =
      c t • Analysis.Vacuum.vector P.dim)
    (hd : quad P.model.basis B.Z (Analysis.Vacuum.vector P.dim) =
      d • Analysis.Vacuum.vector P.dim) :
    B.Derives (Analysis.Vacuum.vector P.dim) := by
  intro v
  simp only [he,hd,pairing_wave,map_smul,inner_smul_right]
  simpa only [pairing_wave] using hc.mul_const (pairing (Analysis.Vacuum.vector P.dim) v)

theorem compact_target_derives (Y : real S.space) (h : S.space.theta Y.val = Y.val) :
    (realTargetLine P P.target Y).Derives (Analysis.Vacuum.vector P.dim) := by
  have ht := lifted_weight P.target (actual_sheets P.dual P.model.howe).2 _
    (Native.squares P.dual P.model.howe).2 (fun k ↦ ((actual_vacua P).tgt k).symm)
    (ClassicalLift.real_lifts P).2 Y h
  refine eigen_derives P _ _ _ ht (fun t ↦ (actual_vacua P).tgt_vac
    (compact_motion P.target Y h t)) ?_
  let a : S.space.k := ⟨_,S.space.mem_k.mpr ⟨Y.prop.1,h⟩⟩
  simp only [Int.cast_sub,Int.cast_natCast]
  exact compact_target_scalar P a

theorem compact_source_derives (Y : real A.space) (h : A.space.theta Y.val = Y.val) :
    (realSourceLine P P.source Y).Derives (Analysis.Vacuum.vector P.dim) := by
  have ht := lifted_weight P.source (actual_sheets P.dual P.model.howe).1 _
    (Native.squares P.dual P.model.howe).1 (fun k ↦ ((actual_vacua P).src k).symm)
    (ClassicalLift.real_lifts P).1 Y h
  refine eigen_derives P _ _ _ ht (fun t ↦ (actual_vacua P).src_vac
    (compact_motion P.source Y h t)) ?_
  let a : A.space.k := ⟨_,A.space.mem_k.mpr ⟨Y.prop.1,h⟩⟩
  simp only [Int.cast_sub,Int.cast_natCast]
  exact compact_source_scalar P a

end BMSZ.Theory.Paper.Howe
