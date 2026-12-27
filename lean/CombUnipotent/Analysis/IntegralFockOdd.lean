import CombUnipotent.Analysis.IntegralFockWeylVacuum

/-! # The vacuum expectation vanishes on the noncompact Cartan summand -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Quantization

theorem op_quarter (D : Adapted C l) (hd : C.d = -1) (x : E) :
    op D (C.L x) (Vacuum.vector l) = I • op D x (Vacuum.vector l) := by
  have h : C.L (C.L x - I • x) = -I • (C.L x - I • x) := by
    rw [map_sub,C.L_sq,hd,map_smul,smul_sub,smul_smul,neg_mul,Complex.I_mul_I,
      neg_neg,one_smul,neg_one_smul,neg_smul]
    abel
  have he := kills D h
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at he
  exact sub_eq_zero.mp he

private theorem reflect (D : Adapted C l) (hd : C.d = -1) (hs : C.ε = -1)
    (S : Module.End ℂ E) (h : ∀ x, S (C.L x) = -C.L (S x)) (x y : E) :
    pairCLM (Vacuum.vector l) (block (op D) S (C.L x) (C.L y) (Vacuum.vector l)) =
    -pairCLM (Vacuum.vector l) (block (op D) S x y (Vacuum.vector l)) := by
  let v := Vacuum.vector l
  have he (a : E) (u : Model l) : pairCLM v (op D a u) =
      -Heisenberg.pairing u (op D (C.J a) v) := by
    rw [pairCLM_apply,adjoint,C.J_sq,hs,hd,neg_one_mul,neg_neg,neg_neg,one_smul]
  rw [block_apply,block_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  change pairCLM v _ = -pairCLM v _
  rw [he,he,h,map_neg,C.comm,map_neg,LinearMap.neg_apply]
  unfold v
  rw [op_quarter D hd,op_quarter D hd]
  simp only [pairing_wave,map_neg,map_smul,inner_neg_left,inner_smul_left,inner_smul_right,
    Complex.conj_I]
  linear_combination -(⟪wave (op D (C.J (S x)) (Vacuum.vector l)),
    wave (op D y (Vacuum.vector l))⟫_ℂ) * Complex.I_sq

variable [FiniteDimensional ℂ E]

theorem quad_orthogonal (D : Adapted C l) (hd : C.d = -1) (hs : C.ε = -1)
    (S : Module.End ℂ E) (h : ∀ x, S (C.L x) = -C.L (S x)) :
    Heisenberg.pairing (quad D S (Vacuum.vector l)) (Vacuum.vector l) = 0 := by
  let g : E ≃ₗ[ℂ] E := { C.L with
    invFun := -C.L
    left_inv := fun x ↦ by change -C.L (C.L x) = x; rw [C.L_sq,hd,neg_one_smul,neg_neg]
    right_inv := fun x ↦ by change C.L (-C.L x) = x; rw [map_neg,C.L_sq,hd,neg_one_smul,neg_neg] }
  have hg : g ∈ C.isometryGroup := C.B_L
  let B := block (op D) S
  let v := Vacuum.vector l
  have hh := congrArg (fun T : Module.End ℂ (Model l) ↦ pairCLM v (T v))
    (axes C B g hg)
  change pairCLM v ((∑ i, B (C.L (base E i)) (C.L (mate C i))) v) = _ at hh
  simp only [LinearMap.sum_apply,map_sum,B,v,reflect D hd hs S h,Finset.sum_neg_distrib] at hh
  have hz := neg_eq_self.mp hh
  rw [← pairCLM_apply,quad,quantize,LinearMap.smul_apply,map_smul,LinearMap.sum_apply,
    map_sum,hz,smul_zero]

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
