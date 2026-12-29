import CombUnipotent.Howe.CompactPredecessor

/-!
# Passing every suffix of a painting with compact target
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
open DualPart Orbit.SYD Counting _root_.Quaternionic

variable {x : ℕ} {xs : DualPart}

theorem compact_source_iff (p : Paint (x :: xs)) :
    CompactSpace (SourceGroup p).G ↔ CompactSpace (groupAt p.tail.kind p.tail.sign).G := by
  rw [SourceGroup,p.dual]

theorem zero_fits (p : Paint (x :: xs)) (hz : (SourceGroup p).sig.dim = 0) :
    FitsPolarization p := by
  unfold Signature.dim at hz
  unfold FitsPolarization
  omega

theorem passes_compact_target (p : Paint xs) [CompactSpace (groupAt p.kind p.sign).G] :
    Passes p := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have hz := compact_target_size p
    have hc := (SourceGroup p).compact_iff_rank.mpr (small_rank (by omega))
    have ht := (compact_source_iff p).mp hc
    exact passes_compact p (ih p.tail) (zero_fits p hz)

theorem compact_tail_passes (p : Paint (x :: xs)) [CompactSpace (SourceGroup p).G] :
    Passes p.tail := by
  have := (compact_source_iff p).mp inferInstance
  exact passes_compact_target p.tail

theorem compact_next_zero {y : ℕ} (p : Paint (x :: y :: xs)) [CompactSpace (SourceGroup p).G] :
    (SourceGroup p.tail).sig.dim = 0 := by
  have := (compact_source_iff p).mp inferInstance
  exact compact_target_size p.tail

end BMSZ.Howe.SmoothTower
