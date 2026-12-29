import CombUnipotent.Howe.ProjectionEscape
import CombUnipotent.Theory.MixedBoundSupportVisible
import CombUnipotent.Theory.GoodOriginColumns

/-!
# Open support for a lift with rank bound one

The bound on the source dimension leaves room for at most one box
after the first column. Thus every nonzero matrix in the graded
support is already on the predicted complex orbit. The polarized
action moves it to the chosen representative.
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

open Orbit.MYD _root_.ACResult Module DualPart Counting

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  (small : (SourceGroup p).sig.dim ≤ bvExtra (x :: xs) (root p.kind) + 1)

include small

theorem rank_one_columns {T : Module.End ℂ (TargetGroup p).V}
    (b : Below T (SquareRoot.orbit p)) (nz : T ≠ 0) :
    HasColumns T (SquareRoot.orbit p) := by
  rw [GoodParameter.targetOrbit] at b ⊢
  let ys := bvCols (x :: xs) (root p.kind)
  have s : ys.tail.sum ≤ 1 := by
    rw [source_columns] at small
    dsimp [ys]
    omega
  have q := bvCols_spec (GoodParameter.paintedInput p)
  rintro (_|(_|n))
  · rw [Orbit.rank_zero,List.drop_zero,show finrank ℂ (TargetGroup p).V =
      (TargetGroup p).sig.dim from (diagramStage p rfl).dimension_eq,q.dimension]
    exact target_size p
  · apply le_antisymm (b 1)
    rw [List.drop_one]
    refine s.trans (Nat.pos_of_ne_zero fun hz ↦ nz ?_)
    rw [powerRank,pow_one] at hz
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  · have e : (ys.drop (n+1+1)).sum = 0 := by
      rw [Nat.add_comm,← List.drop_drop,List.drop_one]
      exact GoodOrigin.single s (fun z hz ↦ q.positive z (List.mem_of_mem_tail hz)) n
    exact le_antisymm (b _) (e.trans_le (Nat.zero_le _))

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : (TargetGroup p).G →* (X →L[ℂ] X)} {v : MarkedCycle}

theorem rank_one_support (h : (paintCycles p).has t v) (hi : ¬ FiniteDimensional ℂ X)
    (F : Layers (TargetGroup p).V X)
    (g : Layers.Good (paintedPaths p) (TargetGroup p).native.K.subtype t F) :
    ∃ T ∈ FamilyBounds.Weak.matrices (A := TargetGroup p) F,
      T ∈ (TargetGroup p).space.p ∧ HasColumns T (SquareRoot.orbit p) := by
  obtain ⟨T,hT,hne⟩ := nonzero_support p h hi F g
  exact ⟨T,hT,FamilyBounds.Weak.supported_in_p (d := atCover p) g hT,
    rank_one_columns p small (FamilyBounds.Weak.bounded_source (atCover p) h.1 g T hT) hne⟩

theorem rank_one_positive (h : (paintCycles p).has t v) (hi : ¬ FiniteDimensional ℂ X) :
    ∃ j ∈ (paintedRanks p).points, 0 < MYD.forget v j :=
  MixedBound.marked_nonzero (atCover p) h.1 (rank_one_support p small h hi)

end BMSZ.Theory.Paper.Howe
