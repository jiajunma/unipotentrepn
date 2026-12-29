import CombUnipotent.Howe.ProjectionZero

/-!
# Zero dual orbits and compact sources

For a nonempty row the predecessor dimension is the rank of
the target nilpotent plus the extra box. Consequently a zero
orbit forces a compact predecessor. A compact target forces
predecessor dimension zero, even in the two-dimensional
quaternionic case.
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

open Orbit.MYD _root_.ACResult DualPart Counting Module

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

theorem zero_columns_iff :
    HasColumns (0 : Module.End ℂ (TargetGroup p).V) (SquareRoot.orbit p) ↔
    (SourceGroup p).sig.dim = bvExtra (x :: xs) (root p.kind) := by
  rw [source_columns,GoodParameter.targetOrbit]
  constructor
  · intro h
    have e := h 1
    rw [powerRank,pow_one,LinearMap.range_zero,finrank_bot] at e
    simpa using e.symm
  intro h
  have ht : (bvCols (x :: xs) (root p.kind)).tail.sum = 0 := by omega
  rintro (_|k)
  · rw [Orbit.rank_zero,List.drop_zero,show finrank ℂ (TargetGroup p).V =
      (TargetGroup p).sig.dim from (diagramStage p rfl).dimension_eq,
      (bvCols_spec (GoodParameter.paintedInput p)).dimension]
    exact target_size p
  have he : ((bvCols (x :: xs) (root p.kind)).drop (k+1)).sum = 0 := by
    rw [Nat.add_comm,← List.drop_drop,List.drop_one]
    have e := congrArg List.sum (List.take_append_drop k (bvCols (x :: xs) (root p.kind)).tail)
    rw [List.sum_append,ht] at e
    omega
  rw [he]
  simp [powerRank]

theorem zero_source_columns (hz : (SourceGroup p).sig.dim = 0) :
    HasColumns (0 : Module.End ℂ (TargetGroup p).V) (SquareRoot.orbit p) := by
  rw [zero_columns_iff]
  have he := source_columns p
  omega

theorem zero_predecessor (hc : HasColumns (0 : Module.End ℂ (TargetGroup p).V)
    (SquareRoot.orbit p)) : CompactSpace (SourceGroup p).G := by
  apply (SourceGroup p).compact_iff_rank.mpr
  apply small_rank
  rw [(zero_columns_iff p).mp hc]
  exact bvExtra_le _ _

variable (P : Choices)

theorem zero_full (hc : HasColumns (0 : Module.End ℂ (TargetGroup p).V) (SquareRoot.orbit p)) :
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  have := zero_predecessor p hc
  have := (compact_source_all P p).1.1
  obtain ⟨v,hv,le⟩ := full_upper P p
  exact (zero_orbit_cycle p hc hv le) ▸ hv

theorem compact_cycle {zs : DualPart} (q : Paint zs) [CompactSpace (groupAt q.kind q.sign).G] :
    (paintCycles q).has (operators (row_rep P q)) q.cycle := by
  cases zs with
  | nil => exact seed_cycle P q
  | cons y ys => exact zero_full q P (zero_source_columns q (compact_target_size q))

theorem linear_first (q : Paint [x]) (hq : q.kind ≠ .M) :
    (paintCycles q).has (operators (row_rep P q)) q.cycle := by
  apply zero_full q P
  apply zero_source_columns
  rw [source_size]
  cases e : q.kind <;> first | rfl | exact (hq e).elim

end BMSZ.Theory.Paper.Howe
