import CombUnipotent.Cartans.RealMatrixRegular

/-! # The commuting involutions on the actual spectrum -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}
omit [FiniteDimensional ℂ V] in
section

def K (C : ClassicalSpace V) (x : V) := C.J (C.L x)

theorem K_J (x : V) : K C (C.J x) = C.J (K C x) := by
  exact congrArg C.J (C.comm x).symm

theorem K_sq (x : V) : K C (K C x) = C.ε • x := by
  rw [K,K,← C.comm,C.J_sq,C.L_sq,smul_smul,mul_assoc,C.d_sq,mul_one]

theorem K_ne {x : V} (h : x ≠ 0) : K C x ≠ 0 := by
  intro hz
  have he := K_sq (C := C) x
  rw [hz,K,map_zero,map_zero] at he
  exact (smul_ne_zero (left_ne_zero_of_mul_eq_one C.ε_sq) h) he.symm

theorem h_J (x y : V) : C.h (C.J x) (C.J y) = conj (C.h x y) := by
  rw [ClassicalSpace.h,← C.comm,C.B_J]
  rfl

theorem h_L (x y : V) : C.h (C.L x) (C.L y) = C.h x y := by
  rw [ClassicalSpace.h,C.comm,C.B_L]
  rfl

theorem h_K (x y : V) : C.h (K C x) (K C y) = conj (C.h x y) := by
  rw [K,K,h_J,h_L]

end

namespace Element
variable (R : Element C)

theorem minus (i : R.Weight) : R.op.HasEigenvalue (-i.val) := by
  obtain ⟨x,hx⟩ := R.exists_vector i
  exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (R.K_weight hx),K_ne hx.2⟩

theorem conjugate (i : R.Weight) : R.op.HasEigenvalue (conj i.val) := by
  obtain ⟨x,hx⟩ := R.exists_vector i
  exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr
    (R.J_weight (HasEigenvector.apply_eq_smul hx)), fun he ↦
    hx.2 (C.J_injective (he.trans (map_zero _).symm))⟩

def partner : Perm R.Weight where
  toFun i := ⟨-i.val,R.minus i⟩
  invFun i := ⟨-i.val,R.minus i⟩
  left_inv i := Subtype.ext (neg_neg i.val)
  right_inv i := Subtype.ext (neg_neg i.val)

def bar : Perm R.Weight where
  toFun i := ⟨conj i.val,R.conjugate i⟩
  invFun i := ⟨conj i.val,R.conjugate i⟩
  left_inv i := Subtype.ext (star_star i.val)
  right_inv i := Subtype.ext (star_star i.val)

theorem partner_val (i : R.Weight) : (R.partner i).val = -i.val := rfl
theorem bar_val (i : R.Weight) : (R.bar i).val = conj i.val := rfl
theorem partner_sq (i : R.Weight) : R.partner (R.partner i) = i := R.partner.left_inv i
theorem bar_sq (i : R.Weight) : R.bar (R.bar i) = i := R.bar.left_inv i
theorem commute (i : R.Weight) : R.bar (R.partner i) = R.partner (R.bar i) :=
  Subtype.ext (map_neg _ i.val)

theorem fixed (i : R.Weight) : R.partner i = i ↔ i.val = 0 := by
  refine Iff.trans (show _ ↔ -i.val = i.val from Subtype.ext_iff) ?_
  exact neg_eq_self

theorem real_weight (i : R.Weight) : R.bar i = i ↔ i.val.im = 0 := by
  exact (show _ ↔ conj i.val = i.val from Subtype.ext_iff).trans Complex.conj_eq_iff_im

theorem compact_weight (i : R.Weight) : R.bar i = R.partner i ↔ i.val.re = 0 := by
  refine Iff.trans (show _ ↔ conj i.val = -i.val from Subtype.ext_iff) ?_
  rw [Complex.ext_iff]
  simp
  constructor <;> intro h <;> linarith

end Element

end BMSZ.Counting.RealMatrix.Regular
