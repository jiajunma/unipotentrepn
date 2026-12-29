import CombUnipotent.CountingProof.FrameContraction

/-! # The positive-frame determinant of a unitary transformation

Ratios of the two upper determinants are intrinsic to the positive plane.
The normalized ratio on a contracted frame starts at one for every choice
of basis and every unitary transformation.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

def weight (X : Frame s) := (upper X.val).det

theorem weight_ne (X : Frame s) : weight X ≠ 0 := upper_ne X

theorem weight_origin (s : GroupLabel) : weight (origin s) = 1 := by
  change (upper (pad (1 : Square s))).det = 1
  rw [upper_pad, det_one]

theorem weight_reframe (X : Frame s) (A : (Square s)ˣ) :
    weight (reframe X A) = weight X * A.val.det := by
  change (upper (X.val * A.val)).det = _
  rw [upper_mul, det_mul]
  rfl

def factor (g : group s) (X : Frame s) := weight (move g X) / weight X

theorem factor_ne (g : group s) (X : Frame s) : factor g X ≠ 0 :=
  div_ne_zero (weight_ne _) (weight_ne _)

theorem factor_one (X : Frame s) : factor 1 X = 1 := by
  rw [factor, move_one, div_self (weight_ne _)]

theorem factor_mul (g h : group s) (X : Frame s) :
    factor (g*h) X = factor g (move h X) * factor h X := by
  rw [factor, factor, factor, move_mul, div_mul_div_cancel₀ (weight_ne _)]

theorem factor_reframe (g : group s) (X : Frame s) (A : (Square s)ˣ) :
    factor g (reframe X A) = factor g X := by
  rw [factor, move_change, weight_reframe, weight_reframe,
    mul_div_mul_right _ _ (Matrix.GeneralLinearGroup.det_ne_zero A)]
  rfl

theorem weight_cont : Continuous (weight (s := s)) :=
  (continuous_subtypeVal.matrix_submatrix Sum.inl id).matrix_det

theorem factor_cont {E : Type*} [TopologicalSpace E] {g : E → group s} {X : E → Frame s}
    (hg : Continuous g) (hx : Continuous X) : Continuous fun u ↦ factor (g u) (X u) :=
  (weight_cont.comp (move_cont hg hx)).div (weight_cont.comp hx) (fun _ ↦ weight_ne _)

def base (g : group s) := factor g (origin s)

theorem base_ne (g : group s) : base g ≠ 0 := factor_ne _ _

theorem base_cont (s : GroupLabel) : Continuous (base (s := s)) :=
  factor_cont continuous_id continuous_const

def ratio (g : group s) (X : Frame s) := factor g X / base g

theorem ratio_ne (g : group s) (X : Frame s) : ratio g X ≠ 0 :=
  div_ne_zero (factor_ne _ _) (base_ne _)

theorem ratio_origin (g : group s) : ratio g (origin s) = 1 :=
  div_self (base_ne g)

theorem ratio_zero (g : group s) (X : Frame s) : ratio g (shrink 0 X) = 1 := by
  rw [ratio, shrink_zero, factor_reframe]
  exact ratio_origin g

theorem ratio_cont {E : Type*} [TopologicalSpace E] {g : E → group s} {X : E → Frame s}
    (hg : Continuous g) (hx : Continuous X) : Continuous fun u ↦ ratio (g u) (X u) :=
  (factor_cont hg hx).div ((base_cont _).comp hg) (fun _ ↦ base_ne _)

end BMSZ.Counting.Metaplectic
