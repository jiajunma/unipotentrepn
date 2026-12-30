import CombUnipotent.AC.HomRealBlocks

/-! # The two block determinants in the signature coordinates -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open Theory.Paper.JAMS.PolarPath
open scoped ComplexConjugate

variable {g : GroupLabel}

def plusPart (A : Sq g) : Matrix (Fin g.2.1) (Fin g.2.1) ℂ :=
  A.submatrix Sum.inl Sum.inl

def minusPart (A : Sq g) : Matrix (Fin g.2.2) (Fin g.2.2) ℂ :=
  A.submatrix Sum.inr Sum.inr

theorem parts_det (A : Sq g) (h : Respects (positive g) A) :
    A.det = (plusPart A).det * (minusPart A).det := by
  have he : A = Matrix.fromBlocks (plusPart A) 0 0 (minusPart A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact h _ _ (by simp [positive])
    | inr i =>
      cases j with
      | inl j => exact h _ _ (by simp [positive])
      | inr j => rfl
  exact (congrArg Matrix.det he).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)

theorem plus_mul (A B : Sq g) (h : Respects (positive g) A) :
    plusPart (A * B) = plusPart A * plusPart B := by
  ext i j
  change (A * B) (.inl i) (.inl j) = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply]
  have hz (k : Fin g.2.2) := h (.inl i) (.inr k) (by simp [positive])
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem minus_mul (A B : Sq g) (h : Respects (positive g) A) :
    minusPart (A * B) = minusPart A * minusPart B := by
  ext i j
  change (A * B) (.inr i) (.inr j) = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply]
  have hz (k : Fin g.2.1) := h (.inr i) (.inl k) (by simp [positive])
  simp only [hz,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

def plusMatrix (g : GroupLabel) :
    blocks (positive g) →* Matrix (Fin g.2.1) (Fin g.2.1) ℂ where
  toFun x := plusPart (direct _ x)
  map_one' := by
    rw [map_one]
    ext i j
    simp [plusPart,Matrix.one_apply]
  map_mul' x y := by rw [map_mul,plus_mul _ _ (direct_blocks x)]

def minusMatrix (g : GroupLabel) :
    blocks (positive g) →* Matrix (Fin g.2.2) (Fin g.2.2) ℂ where
  toFun x := minusPart (direct _ x)
  map_one' := by
    rw [map_one]
    ext i j
    simp [minusPart,Matrix.one_apply]
  map_mul' x y := by rw [map_mul,minus_mul _ _ (direct_blocks x)]

def detPlus (g : GroupLabel) : blocks (positive g) →* ℂˣ :=
  (Matrix.detMonoidHom.comp (plusMatrix g)).toHomUnits

def detMinus (g : GroupLabel) : blocks (positive g) →* ℂˣ :=
  (Matrix.detMonoidHom.comp (minusMatrix g)).toHomUnits

theorem full_det (x : blocks (positive g)) :
    (direct _ x).det = ↑(detPlus g x * detMinus g x) :=
  parts_det _ (direct_blocks x)

end BMSZ.AC.TypeA.HomCompact
