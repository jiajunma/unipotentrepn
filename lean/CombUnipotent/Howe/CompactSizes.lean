import CombUnipotent.Howe.CompactTail

/-!
# Size of the polarization above a compact row

For a nonempty compact predecessor the twice deleted dimension
vanishes. The shifts of the top and the twice deleted rows cancel.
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

variable {x y : ℕ} {xs : DualPart} (p : Paint (x :: y :: xs)) [CompactSpace (SourceGroup p).G]

theorem compact_top_dimension :
    (TargetGroup p).sig.dim = x + y := by
  have r := successive p
  have ht := r.top
  have h := r.twice
  rw [compact_next_zero,r.next,Nat.cast_zero] at h
  simp only [List.sum_cons,Nat.cast_add] at ht
  have : ((TargetGroup p).sig.dim : ℝ) = x + (y : ℝ) := by linarith
  exact_mod_cast this

theorem compact_preceding_dimension :
    ((SourceGroup p).sig.dim : ℝ) = y + p.kind.dual.shift - p.kind.shift := by
  have r := successive p
  have a := r.once
  have t := r.twice
  rw [source_kind,List.sum_cons,Nat.cast_add] at a
  rw [compact_next_zero,r.next,target_kind,Nat.cast_zero] at t
  linarith

theorem compact_fits_iff :
    FitsPolarization p ↔ (p.kind = .C ∨ p.kind = .M → y < x) := by
  have r := (SourceGroup p).compact_iff_rank.mp inferInstance
  have a := (TargetGroup p).sig.valid
  have b := (SourceGroup p).sig.valid
  have e := compact_top_dimension p
  have f := compact_preceding_dimension p
  have o := (successive p).ordered
  have hz : (TargetGroup p).sig.rank = 0 → (SourceGroup p).sig.dim = 0 :=
    fun h ↦ @compact_target_size _ _ p ((TargetGroup p).compact_iff_rank.mpr h)
  unfold Signature.rank at r hz
  rw [target_kind] at a hz
  rw [source_kind] at b r
  unfold FitsPolarization
  cases k : p.kind <;>
    simp only [k,Kind.dual,Kind.shift,Valid,Signature.dim] at a b r e f hz ⊢ <;>
    simp only [reduceCtorEq,or_true,or_false,true_implies,false_implies,iff_true] <;>
    simp only [Nat.min_eq_zero_iff] at r hz
  case C | M =>
    have h : (SourceGroup p).sig.p + (SourceGroup p).sig.q = y + 1 := by
      have : (((SourceGroup p).sig.p + (SourceGroup p).sig.q : ℕ) : ℝ) = y + 1 := by linarith
      exact_mod_cast this
    omega
  case Dstar =>
    have h : (SourceGroup p).sig.p + (SourceGroup p).sig.q + 1 = y := by
      have : (((SourceGroup p).sig.p + (SourceGroup p).sig.q + 1 : ℕ) : ℝ) = y := by
        rw [Nat.cast_add _ 1,Nat.cast_one]
        linarith
      exact_mod_cast this
    omega
  all_goals omega

end BMSZ.Howe.SmoothTower
