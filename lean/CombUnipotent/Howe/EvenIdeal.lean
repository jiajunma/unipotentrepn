import CombUnipotent.Howe.EvenQuotient
import CombUnipotent.Howe.PacketAction
import CombUnipotent.Howe.CompactTowerAll

/-! # The greatest stable ideal for the smooth lift from a line -/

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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

open BMSZ.Howe (schrodingerTarget schrodingerCCR targetWeyl_maximal joint_constancy)
open ClassicalSpace ClassicalSpace.PolarOrbit
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))

theorem oscillator_stable (g : (TargetGroup p).space.isometryGroup) (u : matrixEnvelope p)
    (hu : u ∈ TwoSidedIdeal.ker (schrodingerTarget Q)) :
    AC.Isometry.twist g u ∈ TwoSidedIdeal.ker (schrodingerTarget Q) := by
  let : Nontrivial (Analysis.Model Q.dim) := ⟨_,_,Analysis.Heisenberg.vector_nonzero Q.dim⟩
  rw [TwoSidedIdeal.mem_ker] at hu ⊢
  exact ((joint_constancy Q.model.howe (schrodingerCCR Q) u 0
    (hu.trans (map_zero _).symm)).1 g).trans hu

variable (h : (SourceGroup p).sig.dim = 1)
include h

theorem line_maximal : IsCoatom (TwoSidedIdeal.ker (schrodingerTarget Q)) := by
  let : Nontrivial (Analysis.Model Q.dim) := ⟨_,_,Analysis.Heisenberg.vector_nonzero Q.dim⟩
  exact targetWeyl_maximal Q.model.howe (schrodingerCCR Q) ((defining_dim (SourceGroup p)).trans h)

theorem line_annihilator :
    Annihilator.ideal (skewDiff (atCover p) (row_smooth P p)) =
      TwoSidedIdeal.ker (schrodingerTarget Q) := by
  have : CompactSpace (SourceGroup p).G := (SourceGroup p).compact_iff_rank.mpr (small_rank h.le)
  have := (compact_source_all P p).1.1
  let d : matrixEnvelope p →ₐ[ℂ] Module.End ℂ (row_rep P p).V :=
    skewDiff (atCover p) (row_smooth P p)
  exact (Annihilator.maximal (d := d) (line_maximal p Q h)).mp (oscillator_kernel p P Q)

theorem first_ideal : rowIdeal p = TwoSidedIdeal.ker (schrodingerTarget Q) := by
  have m := line_maximal p Q h
  have s := rowIdeal_spec p (rowBasis p)
  have e : TwoSidedIdeal.ker (schrodingerTarget Q) ≤ rowIdeal p := by
    refine s.2 ⟨m.1,?_,oscillator_stable p Q⟩
    rw [← line_annihilator p standard Q h]
    obtain ⟨b,hb⟩ := adapted_exists (paintedSig p)
    exact (paper_kernel_test p (row_smooth standard p) hb).mp (native_paper_kernel p standard hb)
  exact (e.eq_of_not_lt fun lt ↦ s.1.1 (m.2 _ lt)).symm

end BMSZ.Theory.Paper.Howe
