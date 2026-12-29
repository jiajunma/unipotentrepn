import CombUnipotent.Annihilator.MirrorTransport
import CombUnipotent.Annihilator.RealWall

/-! # Real tests for affine mirrors of complex weights
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def wallValue (t : ℝ) (a : R.positive × ℤ) (x : B.Weight) : ℝ :=
  (R.wallForm a x).re + t * (R.wallForm a x).im

theorem wallValue_eq (t : ℝ) (a : R.positive × ℤ) (x : B.Weight) :
    R.wallValue t a x = (x (R.coroot a.1.val)).re + t * (x (R.coroot a.1.val)).im - a.2 := by
  simp only [wallValue, wallForm, Complex.sub_re, Complex.sub_im, Complex.intCast_re,
    Complex.intCast_im]
  ring

theorem wallValue_neg (t : ℝ) (a : R.positive × ℤ) (x : B.Weight) :
    R.wallValue t a (R.mirror a x) = -R.wallValue t a x := by
  simp only [wallValue, R.wall_neg, Complex.neg_re, Complex.neg_im]
  ring

theorem wallValue_change (t : ℝ) (a b : R.positive × ℤ) :
    ∃ m : ℝ, ∀ x, R.wallValue t b (R.mirror a x) =
      R.wallValue t b x - m * R.wallValue t a x := by
  obtain ⟨m, hm⟩ := R.root_integer a.1 b.1
  refine ⟨m, fun x ↦ ?_⟩
  unfold wallValue
  rw [R.wall_change, hm]
  exact RealWall.project_change t _ _ m

theorem wallValue_transport (t : ℝ) (a b : R.positive × ℤ) :
    ∃ (c : R.positive × ℤ) (u : ℝ), u ≠ 0 ∧
      (∀ x, R.wallValue t b (R.mirror a x) = u * R.wallValue t c x) ∧
      R.mirror b * R.mirror a = R.mirror a * R.mirror c := by
  obtain ⟨c, d, hd, he, hm⟩ := R.mirror_transport a b
  have hne : d ≠ 0 := fun h ↦ by rw [h] at hd; norm_num at hd
  refine ⟨c, d, by exact_mod_cast hne, fun x ↦ ?_, hm⟩
  simp only [wallValue, he, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im]
  ring

theorem wallValue_finite (t : ℝ) (o x : B.Weight) :
    {a | R.wallValue t a x / R.wallValue t a o < 0}.Finite := by
  let f (y : B.Weight) (a : R.positive) :=
    (y (R.coroot a.val)).re + t * (y (R.coroot a.val)).im
  simp only [R.wallValue_eq]
  exact RealWall.finite_crossings (f x) (f o)

end BMSZ.Counting.Continuation.AV.Flag.Roots
