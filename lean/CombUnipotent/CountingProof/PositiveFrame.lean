import CombUnipotent.CountingProof.UnitarySpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.UnitInterval

/-! # Positive frames for the metaplectic construction

Use arbitrary positive frames for the signed Hermitian form. Their positive
part is always invertible. The space of positive planes is parametrized
by graphs, so the automorphy factor can be computed on these frames without
choosing coordinates separately at every point.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

abbrev PIndex (s : GroupLabel) := Fin s.2.1
abbrev NIndex (s : GroupLabel) := Fin s.2.2
abbrev Rect (s : GroupLabel) := Matrix (Axis s) (PIndex s) ℂ
abbrev Square (s : GroupLabel) := Matrix (PIndex s) (PIndex s) ℂ

def upper (X : Rect s) : Square s := X.submatrix Sum.inl id

def lower (X : Rect s) : Matrix (NIndex s) (PIndex s) ℂ := X.submatrix Sum.inr id

def pad (A : Square s) : Rect s := Matrix.of (Sum.elim A 0)

theorem upper_pad (A : Square s) : upper (pad A) = A := rfl
theorem lower_pad (A : Square s) : lower (pad A) = 0 := rfl

theorem pad_mul (A B : Square s) : pad A * B = pad (A * B) := by
  ext i j
  cases i
  · rfl
  · change (∑ k, (0 : ℂ) * B k j) = 0
    simp

theorem upper_mul (X : Rect s) (A : Square s) :
    upper (X * A) = upper X * A := rfl

def Positive (X : Rect s) : Prop :=
  ∀ v : PIndex s → ℂ, v ≠ 0 → 0 < (Q s (X *ᵥ v) (X *ᵥ v)).re

abbrev Frame (s : GroupLabel) := {X : Rect s // Positive X}

theorem positive_iff (X : Rect s) : Positive X ↔
    ∀ v : PIndex s → ℂ, v ≠ 0 →
      (∑ i, Complex.normSq ((lower X *ᵥ v) i)) < ∑ i, Complex.normSq ((upper X *ᵥ v) i) := by
  have hu (i : PIndex s) (v : PIndex s → ℂ) : (X *ᵥ v) (.inl i) = (upper X *ᵥ v) i := rfl
  have hl (i : NIndex s) (v : PIndex s → ℂ) : (X *ᵥ v) (.inr i) = (lower X *ᵥ v) i := rfl
  simp [Positive, Q, Fintype.sum_sum_type, Covariant.sign, hu, hl, Complex.mul_conj,
    Complex.re_sum, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_pos]

theorem upper_invertible (X : Frame s) : IsUnit (upper X.val) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  by_contra hn
  have h := (positive_iff _).mp X.property (x - y) (sub_ne_zero.mpr hn)
  rw [mulVec_sub (upper X.val), he, sub_self] at h
  have hl := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ ↦ Complex.normSq_nonneg ((lower X.val *ᵥ (x - y)) i))
  simpa using hl.trans_lt h

theorem upper_ne (X : Frame s) : (upper X.val).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (upper_invertible X))

def origin (s : GroupLabel) : Frame s :=
  ⟨pad 1, (positive_iff _).mpr fun v hv ↦ by
    simpa only [upper_pad, lower_pad, one_mulVec, zero_mulVec, Pi.zero_apply,
      map_zero, Finset.sum_const_zero] using coordinate_pos v hv⟩

def reframe (X : Frame s) (A : (Square s)ˣ) : Frame s :=
  ⟨X.val * A.val, fun v hv ↦ by
    rw [← mulVec_mulVec]
    exact X.property _ (fun h ↦ hv ((Matrix.mulVec_injective_iff_isUnit.mpr A.isUnit)
      (h.trans (mulVec_zero A.val).symm)))⟩

def move (g : group s) (X : Frame s) : Frame s :=
  ⟨projection s g * X.val, fun v hv ↦ by
    rw [← mulVec_mulVec, form_preserved g]
    exact X.property v hv⟩

theorem move_one (X : Frame s) : move 1 X = X := by
  apply Subtype.ext
  simp [move]

theorem move_mul (g h : group s) (X : Frame s) : move (g*h) X = move g (move h X) := by
  apply Subtype.ext
  simp [move, Matrix.mul_assoc]

theorem move_change (g : group s) (X : Frame s) (A : (Square s)ˣ) :
    move g (reframe X A) = reframe (move g X) A :=
  Subtype.ext (Matrix.mul_assoc _ _ _).symm

end BMSZ.Counting.Metaplectic
