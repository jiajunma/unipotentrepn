import CombUnipotent.Theory.WavefrontNullCoordinates

/-! # The ambient determinant along the smaller parabolic -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Module BMSZ.ClassicalSpace

variable (u : F.Coordinates k)

theorem large_choice (δ : Bool) (t : u.frame.native.large) :
    choice R δ t = 1 := by
  cases δ
  · rfl
  exact (nullMap_isotropic u).det_stabilizer (nullMap_half u)
    (R.native.defining.data.rep t.val).prop.1 (nullMap_stable u t)

theorem small_choice (δ : Bool) (t : u.frame.native.W.small) :
    choice U δ t = 1 := by
  rw [← restrict_right (F.d k),F.right]
  exact large_choice u δ ⟨_,u.frame.native.diagonal.small t⟩

theorem middle_choice (δ : Bool) (g : A.G) :
    choice U δ (u.frame.embedding g) = choice A δ g := by
  have h : choice R δ ((F.d k).j g * (F.d k).ι (u.frame.embedding g)) = 1 := by
    rw [F.left,F.right]
    exact large_choice u δ ⟨_,u.frame.native.diagonal.diagonal g⟩
  rw [block] at h
  have hn : choice A δ g * choice U δ (u.frame.embedding g) ≠ 0 := by rw [h]; simp
  exact mul_left_cancel₀ (left_ne_zero_of_mul hn) (h.trans (choice_square A δ g).symm)

theorem direction_choice (δ : Bool) {d : ℝ → U.G} (h : Direction d) (t : ℝ) :
    choice U δ (d t) = 1 := by
  rw [← add_halves t,h.add,map_mul,choice_square]

end BMSZ.Theory.WavefrontRow
