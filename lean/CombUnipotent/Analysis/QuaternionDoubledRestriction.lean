import CombUnipotent.Analysis.QuaternionDoubledDiagonal

/-! # The exact vacuum tensor identity on both embedded factors -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

def value (t r : ℝ) := ∏ i, RankOne.overlap (QuaternionFrames.weights t r i)

theorem product_split (t : ℝ) (r : Coord 2) :
    (∏ i, RankOne.overlap (pairWeight t r i)) = value t (r 0) * value t (r 1) := by
  rw [Fin.prod_univ_add (a := 8) (b := 8)]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦
    congrArg RankOne.overlap (weight₁ t r i)) (Finset.prod_congr rfl fun i _ ↦
    congrArg RankOne.overlap (weight₂ t r i))

theorem value_plane (g : Sp) (h : Ostar) :
    (value (QMat.sp.radial g) (QMat.orth.radial h) : ℂ) = QMat.pairOsc.vacuum (g,h) := by
  rw [QuaternionFrames.vacuum QMat.pairOsc QMat.pairLift_fixed QMat.axis_scale,
    ← QuaternionFrames.overlap]
  rfl

theorem restrict (h j : Ostar) (g : Sp) :
    osc.vacuum (QFour.block (h,j),g) = QMat.pairOsc.vacuum (g,h) * QMat.pairOsc.vacuum (g,j) := by
  rw [vacuum_product,product_split,← value_plane,← value_plane,← Complex.ofReal_mul]
  simp only [QFour.coord_pair,Matrix.cons_val_zero,Matrix.cons_val_one]
  rcases le_total (QMat.orth.radial h) (QMat.orth.radial j) with e|e
  · rw [max_eq_right e,min_eq_left e,mul_comm]
  · rw [max_eq_left e,min_eq_right e]

def embed (h : Ostar) := QFour.block (h,1)

theorem restriction (h : Ostar) (g : Sp) :
    osc.vacuum (embed h,g) = QMat.pairOsc.vacuum (g,h) * QMat.pairOsc.vacuum (g,1) :=
  restrict h 1 g

theorem divergent :
    ¬ Integrable (fun p : Sp × Ostar ↦ osc.vacuum (embed p.2,p.1)) (QMat.ds.prod QMat.dh) := by
  simp only [restriction]
  exact QMat.no_fubini.1


end BMSZ.Analysis.Principal.Model.Doubled
