import CombUnipotent.Annihilator.Reorder
import CombUnipotent.Annihilator.TriangularSpan
import CombUnipotent.Annihilator.PositiveBracket
import CombUnipotent.Annihilator.ChamberDirection

/-! # Negative commutators lower the word filtration
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- A nonzero bracket of the two negative root vectors lies on a
specified negative root line. -/
theorem negative_bracket (a b : R.positive) (hn : ⁅R.negative a, R.negative b⁆ ≠ 0) :
    ∃ (c : R.positive) (r : ℂ), ⁅R.negative a, R.negative b⁆ = r • R.negative c := by
  have hr : B.HasRoot (-(a.val+b.val)) ⁅R.negative a, R.negative b⁆ := by
    refine ⟨hn, fun H ↦ ?_⟩
    rw [leibniz_lie, (R.negative_root a).2 H, (R.negative_root b).2 H,
      smul_lie, lie_smul, neg_add, LinearMap.add_apply, add_smul]
  obtain ⟨H,hH⟩ := R.positive_cartan
  have ht : 0 < ((a.val+b.val) H).re := by
    rw [LinearMap.add_apply, Complex.add_re]
    linarith [hH a,hH b]
  have hz : -(a.val+b.val) ≠ 0 := neg_ne_zero.mpr (fun e ↦ by simp [e] at ht)
  have hp : a.val+b.val ∈ R.positive := by
    rcases B.positive_or_neg_of_hasRoot hz hr with h | h
    · have tmp := hH ⟨_, (R.complete _).mpr h⟩
      change 1 ≤ ((-(a.val+b.val)) H).re at tmp
      rw [LinearMap.neg_apply, Complex.neg_re] at tmp
      linarith
    · rw [neg_neg] at h
      exact (R.complete _).mpr h
  exact ⟨⟨a.val+b.val,hp⟩, R.negative_line _ (Flag.in_generalized hr)⟩

theorem lower_closed (a b : R.positive) :
    R.lower a * R.lower b - R.lower b * R.lower a ∈ Word.interval R.lower 0 2 := by
  rw [lower, lower, ← D.bracket_gen, LieAlgebra.ad_apply]
  by_cases hn : ⁅R.negative a, R.negative b⁆ = 0
  · rw [hn, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨c,r,he⟩ := R.negative_bracket a b hn
  rw [he, map_smul]
  apply Submodule.smul_mem
  simpa only [word, List.map_singleton, List.prod_singleton, lower] using
    (Word.member R.lower (m := 0) (n := 2) [c] (by simp) (by simp))

end BMSZ.Counting.Continuation.AV.Flag.Roots
