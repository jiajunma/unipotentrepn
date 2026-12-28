import CombUnipotent.Theory.SiegelBasisReverse

/-! # A unitary bilinear matrix and its real structure -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

variable {m n : ℕ} {b : Bool}
  {i j : Fin m}

theorem symmetric (h : m = degree b n) :
    (matrix b m)ᵀ = SiegelGenerator.sign b • matrix b m := by
  ext i j
  rw [Matrix.transpose_apply,Matrix.smul_apply,matrix,Matrix.of_apply,Matrix.of_apply]
  by_cases hj : j = i.rev
  · rw [hj,Fin.rev_rev,ite_eq_left rfl,ite_eq_left rfl,reversed h,smul_eq_mul]
  have hi : i ≠ j.rev := fun he ↦ hj (by rw [he,Fin.rev_rev])
  rw [ite_eq_right hi,ite_eq_right hj,smul_zero]

theorem unitary (b : Bool) (m : ℕ) : (matrix b m)ᵀ * matrix b m = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  ext i
  rw [dual,evaluate,Fin.rev_rev,← mul_assoc,square,one_mul]

def form (h : m = degree b n) : Form (Fin m) b where
  J := matrix b m
  T := (matrix b m)ᵀ
  left := unitary b m
  right := mul_eq_one_comm.mp (unitary b m)
  symmetry := symmetric h

theorem paired (h : m = degree b n) : SiegelHighest.Paired (form h) :=
  fun _ _ he ↦ ite_eq_right he

def conjugate (b : Bool) (m : ℕ) : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) where
  toFun x i := phase b i.rev * conj (x i.rev)
  map_add' := by
    intro x y
    ext i
    rw [Pi.add_apply,map_add,mul_add,Pi.add_apply]
  map_smul' := by
    intro c x
    ext i
    rw [Pi.smul_apply,smul_eq_mul,map_mul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem apply (b : Bool) (v : Fin m → ℂ) (i : Fin m) :
    conjugate b m v i = phase b i.rev * conj (v i.rev) := rfl

theorem conjugate_sq (h : m = degree b n) (v : Fin m → ℂ) :
    conjugate b m (conjugate b m v) = SiegelGenerator.sign b • v := by
  ext i
  rw [apply,apply,Fin.rev_rev,map_mul,fixed,starRingEnd_self_apply,reversed h,Pi.smul_apply,
    smul_eq_mul,← mul_assoc,mul_assoc (SiegelGenerator.sign b),square,mul_one]

end BMSZ.Theory.SiegelBasis
