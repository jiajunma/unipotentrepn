import CombUnipotent.Howe.CoreFibre
import CombUnipotent.Howe.CoreHalf
import CombUnipotent.Howe.CorePower

/-! # The PBW upper bound and the stable annihilator of a simple smooth action -/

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
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Y : Action (groupAt p.kind p.sign).G}
  (hw : CasselmanWallach (atCover p) (operators Y))

variable {v : MarkedCycle} (h : (paintCycles p).has (operators Y) v)

include h

theorem graded_upper (L : Layers (groupAt p.kind p.sign).V Y.V)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype (operators Y) L) :
    2 * traceDimension p (gradedSet p L) ≤ traceDimension p (stratum p) :=
  AC.Boundary.support_upper (stratum_nonempty p)
    (fun _ hx ↦ Weak.supported_in_p (d := atCover p) g hx) (support_closure p L h g)

theorem skewDiff_upper :
    AV.DualSpace.dim (rowVariety p (Annihilator.ideal (skewDiff (atCover p) hw))) ≤
      traceDimension p (stratum p) := by
  obtain ⟨M,⟨r,l⟩,_⟩ := target_coordinates (pair (row_pair p)) hw
  rw [skewDiff_ann p hw r]
  obtain ⟨L,g,hi⟩ := compact_dimension p r l
  exact hi.trans (graded_upper p h L g)

variable (a : DefiningBasis (groupAt p.kind p.sign))
  (hc : definingKernel p a ⊆ Annihilator.ideal (skewDiff (atCover p) hw))
  (lo : traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)))

include hc lo

theorem skewDiff_power :
    ∃ n, MixedBound.Power (rowIdeal p) n (Annihilator.ideal (skewDiff (atCover p) hw)) :=
  rowIdeal_power p a lo hc (skewDiff_upper p hw h)

theorem skewDiff_nonzero [Nontrivial Y.V] : v ≠ 0 := by
  obtain ⟨M,⟨r,l⟩,_⟩ := target_coordinates (pair (row_pair p)) hw
  rw [skewDiff_ann p hw r] at hc
  exact lower_visible p r l h ((rowIdeal_lower p a).mpr lo) hc

theorem skewDiff_simple (hi : Y.Simple) :
    rowIdeal p ≤ Annihilator.ideal (skewDiff (atCover p) hw) ∧ v ≠ 0 := by
  have : Nontrivial Y.V := hi.1
  obtain ⟨m,hm⟩ := skewDiff_power p hw h a hc lo
  exact ⟨skewDiff_kills _ hw (rowIdeal_spec p a).1.2.2 hi hm,skewDiff_nonzero p hw h a hc lo⟩

end BMSZ.Theory.Paper.Howe
