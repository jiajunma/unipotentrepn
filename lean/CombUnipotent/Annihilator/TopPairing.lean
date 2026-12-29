import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.PositiveCone
import CombUnipotent.Annihilator.WeightLinkage

/-! # Strict comparison with a constituent by the positive pairing
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem factor_increases_pairing [Fintype R.weyl] {ξ η x : B.Weight}
    (hx : ∀ a : R.positive, 0 < R.pairing a.val x)
    (hi : Z.label η ∈ Z.factors ξ) (hne : ξ ≠ η) :
  R.pairing η x < R.pairing ξ x := by
  obtain ⟨m, e⟩ := Z.label_le R.lowered ξ η hi
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, R.total_zero] at e
    exact hne (sub_eq_zero.mp e)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
  simp only [Pi.zero_apply] at ha
  have hpos : 0 < (R.total m (R.direction x)).re := by
    rw [R.total_re]
    refine Finset.sum_pos' ?_ ?_
    · intro b _
      rw [R.direction_eval x b.val]
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hx b))
    · refine ⟨a, Finset.mem_univ a, ?_⟩
      rw [R.direction_eval x a.val]
      exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) (hx a)
  rw [← e, LinearMap.sub_apply, Complex.sub_re, R.direction_eval x ξ, R.direction_eval x η] at hpos
  exact sub_pos.mp hpos

end BMSZ.Counting.Continuation.AV.Standards
