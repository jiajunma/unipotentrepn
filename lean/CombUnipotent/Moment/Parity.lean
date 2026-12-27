import CombUnipotent.Moment.OrthogonalSum

/-! # Parity and balance of grades without a real structure -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable (C : Space ε d V)

theorem isotropic (hd : d = -1) {a : ℂ} (ha : a*a = 1) :
    eigenspace C.S a ≤ C.B.orthogonal (eigenspace C.S a) := by
  subst d
  intro x hx
  rw [BilinForm.mem_orthogonal_iff]
  intro y hy
  have h := C.mult y x
  rw [mem_eigenspace_iff.mp hx,mem_eigenspace_iff.mp hy,BilinForm.smul_left,
    BilinForm.smul_right,← mul_assoc,ha,one_mul,neg_one_mul] at h
  exact neg_eq_self.mp h.symm

theorem grade_nd (hd : d = 1) {a : ℂ} (ha : a*a = 1) :
    (C.B.restrict (eigenspace C.S a)).Nondegenerate := by
  subst d
  apply C.B.nondegenerate_restrict_of_disjoint_orthogonal C.reflexive
  rw [Submodule.disjoint_def]
  intro x hx h
  rw [BilinForm.mem_orthogonal_iff] at h
  apply C.nd.2
  intro y
  have he : C.S y + a • y ∈ eigenspace C.S a := by
    rw [mem_eigenspace_iff,map_add,C.inv,map_smul,smul_add,smul_smul,ha,one_smul,add_comm]
  have hz := h _ he
  rw [BilinForm.add_left,C.move,mem_eigenspace_iff.mp hx,one_mul,
    BilinForm.smul_left,BilinForm.smul_right,← two_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).resolve_left
    (left_ne_zero_of_mul (ha.trans_ne one_ne_zero))

variable [FiniteDimensional ℂ V]

theorem balance (hd : d = -1) : C.dim 1 = C.dim (-1) := by
  have hp := Submodule.finrank_mono (C.isotropic (a := 1) hd (one_mul _))
  have hn := Submodule.finrank_mono (C.isotropic (a := -1) hd (by simp))
  rw [BilinForm.finrank_orthogonal C.nd] at hp hn
  have ht := C.dim_total
  unfold dim at ht ⊢
  omega

theorem even (hd : d = 1) (hε : ε = -1) {a : ℂ} (ha : a*a = 1) :
    C.dim a % 2 = 0 := by
  subst ε
  apply skew_even (C.grade_nd hd ha)
  intro x y
  change C.B x.val y.val = -C.B y.val x.val
  rw [C.swap y.val,neg_one_mul]

end Space

end BMSZ.Moment
