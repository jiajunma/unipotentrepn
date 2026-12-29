import CombUnipotent.Annihilator.MirrorValues
import CombUnipotent.Annihilator.NextLevel
import CombUnipotent.Annihilator.RegularShift
import Mathlib.Analysis.Real.Cardinality

/-! # A chamber incident to a complex weight
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Project every complex affine coroot evaluation at z to a real number
without introducing a zero. A small shift by the positive root sum selects
a chamber at z, including points on intersections of walls. -/
theorem incident_base (z : B.Weight) :
    ∃ (t : ℝ) (o : B.Weight), (∀ a, R.wallValue t a o ≠ 0) ∧
      (∀ a, 0 ≤ R.wallValue t a z / R.wallValue t a o) ∧
      ∀ a, R.wallValue t a z / R.wallValue t a o = 0 ↔ R.wallForm a z = 0 := by
  obtain ⟨t, ht⟩ := RealWall.avoid_slope (fun a ↦ R.wallForm a z) Set.not_countable_univ
  let σ := ∑ b ∈ R.positive, b
  let x (a : R.positive) := (z (R.coroot a.val)).re + t * (z (R.coroot a.val)).im
  let s (a : R.positive) := (σ (R.coroot a.val)).re
  have hs (a) : 0 < s a := zero_lt_one.trans_le (R.positive_sum_pair a)
  obtain ⟨e, _, he⟩ := RealWall.next_level x s hs
  let o := z + (e : ℂ) • σ
  have ho (a : R.positive × ℤ) : R.wallValue t a o = x a.1 + e * s a.1 - (a.2 : ℝ) := by
    have hi : (σ (R.coroot a.1.val)).im = 0 := by
      obtain ⟨m, hm⟩ := R.lattice_integer R.positive_sum_mem a.1.val a.1.prop
      dsimp only [σ]
      rw [hm, Complex.intCast_im]
    rw [R.wallValue_eq]
    simp only [o, x, s, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hi]
    ring
  have hn (a) : R.wallValue t a o ≠ 0 := (ho a).symm ▸ (he a.1 a.2).1
  refine ⟨t, o, hn, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [ho, R.wallValue_eq]
    exact (he a.1 a.2).2
  · rw [div_eq_zero_iff, or_iff_left (hn a)]
    refine ⟨ht a, fun h ↦ ?_⟩
    simp [wallValue, h]

end BMSZ.Counting.Continuation.AV.Flag.Roots
