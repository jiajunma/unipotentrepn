import CombUnipotent.Homogeneous.FrameBasis

/-! # The linear system of a matrix cocycle on the lifts -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {ι L : Type*} [Field L]
variable {X : Type*} [Fintype ι] [DecidableEq ι] (D : X → X → Matrix ι ι L)

/-- Normalization and transitivity on a single geometric fibre. -/
def FibreCocycle : Prop :=
  (∀ x, D x x = 1) ∧ ∀ x y z, D x y * D y z = D x z

/-- Compatible vectors on the lifts. -/
def compatible : Submodule L (X → ι → L) where
  carrier := {v | ∀ x y, (D x y).mulVec (v y) = v x}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro v w hv hw x y
    rw [Pi.add_apply,Pi.add_apply,Matrix.mulVec_add,hv x y,hw x y]
  smul_mem' := by
    intro a v hv x y
    rw [Pi.smul_apply,Pi.smul_apply,Matrix.mulVec_smul,hv x y]

variable {D}

theorem FibreCocycle.column (h : FibreCocycle D) (z : X) (j : ι) :
    (fun x ↦ (D x z).col j) ∈ compatible D := by
  intro x y
  rw [← Matrix.col_mul_eq_mulVec_col,h.2 x y z]

theorem FibreCocycle.diagonal (h : FibreCocycle D) (x : X) (j : ι) :
    (D x x).col j = Pi.basisFun L ι j := by
  rw [h.1,Pi.basisFun_apply,← Matrix.mulVec_single_one,Matrix.one_mulVec]

theorem FibreCocycle.det (h : FibreCocycle D) (x y : X) : (D x y).det ≠ 0 := by
  have he := congrArg Matrix.det (h.2 x y x)
  rw [Matrix.det_mul,h.1,Matrix.det_one] at he
  exact left_ne_zero_of_mul (he.symm ▸ one_ne_zero)

theorem FibreCocycle.frame_det (h : FibreCocycle D) (U : X → Matrix ι ι L)
    (hu : ∀ x y, D x y * U y = U x) {z : X} (hz : (U z).det ≠ 0) (x : X) :
    (U x).det ≠ 0 := by
  rw [← hu x z,Matrix.det_mul]
  exact mul_ne_zero (h.det x z) hz

end BMSZ.Homogeneous
