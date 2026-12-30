import CombUnipotent.Howe.PacketAction
import CombUnipotent.AC.PBWSymbols

/-! # Saturating a marked point for an action killed by the stable ideal -/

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

open ClassicalSpace ClassicalSpace.PolarOrbit

theorem stable_saturation {T : Module.End ℂ (TargetGroup p).V} (ht : T ∈ stratum p)
    (hv : tracePoint (TargetGroup p).space T ∈ rowVariety p (rowIdeal p)) :
    tracePoint (TargetGroup p).space '' stratum p ⊆ rowVariety p (rowIdeal p) := by
  have e : AC.Isometry.core (rowIdeal p) = rowIdeal p := by
    refine le_antisymm (AC.Isometry.core_le _) ?_
    intro u hu
    exact (AC.Isometry.mem_core _ _).mpr fun g ↦ (rowIdeal_spec p (rowBasis p)).1.2.2 g u hu
  rintro _ ⟨x,hx,rfl⟩
  rw [stratum,shape_orbit ht] at hx
  obtain ⟨g,hg,rfl⟩ := hx
  let a : (TargetGroup p).space.isometryGroup := ⟨g,hg⟩
  rw [← e,rowVariety,AC.Isometry.core_variety]
  exact Set.mem_iUnion.mpr ⟨a⁻¹,_,hv,AC.ClassicalOrbit.dual_trace a⁻¹ T⟩

theorem top_of_cycle (h : (paintCycles p).has (operators Y) p.cycle)
    (hk : rowIdeal p ≤ Annihilator.ideal (skewDiff (atCover p) hw)) :
    tracePoint (TargetGroup p).space '' stratum p ⊆ rowVariety p (rowIdeal p) := by
  obtain ⟨M,⟨r,l⟩,_⟩ := target_coordinates (pair (row_pair p)) hw
  obtain ⟨F,g,a⟩ := M.exists_good l
  obtain ⟨L,w,e⟩ := compare_support p r F g a
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (Homogeneous.paint_ne p)
  obtain ⟨hj,hx⟩ := (points_iff p h le_rfl L w).mpr rfl (forgetPoint i) (by
    rw [weak_point (Homogeneous.paint_multiplicity p) hi]; exact zero_lt_one)
  obtain ⟨hp,hc,_⟩ := Cycle.representative_spec (Cycle.orbitRanks_mem.mp hj)
  let T := (paintedRanks p).matrix (forgetPoint i)
  have hm : T ∈ Symbols.support (TargetGroup p).space F.Gr := e.symm ▸
    (show T ∈ gradedSet p L from hx)
  apply stable_saturation p (T := T) ⟨hp.1,hc⟩
  rw [skewDiff_ann p hw r] at hk
  exact (AV.enveloping _).antitone hk (Symbols.support_subset g a ⟨T,hm,rfl⟩)

end BMSZ.Theory.Paper.Howe
