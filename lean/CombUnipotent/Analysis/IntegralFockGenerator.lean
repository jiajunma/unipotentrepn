import CombUnipotent.Analysis.IntegralFockUniversal
import CombUnipotent.Analysis.SymplecticPoint

/-! # The complexified Schrödinger generators in an adapted symplectic frame -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

def realOp (l : ℕ) : Phase l →ₗ[ℝ] Module.End ℂ (Model l) where
  toFun x := (generator (Symplectic.point x 0).q (Symplectic.point x 0).p).toLinearMap
  map_add' x y := by
    ext v z
    let a := Symplectic.point x 0
    let b := Symplectic.point y 0
    change position (a.q + b.q) v z + momentum (a.p + b.p) v z =
      position a.q v z + momentum a.p v z + (position b.q v z + momentum b.p v z)
    simp only [position_apply,momentum_apply,map_add,add_dot,Complex.ofReal_add]
    ring
  map_smul' c x := by
    ext v z
    let a := Symplectic.point x 0
    change position (c • a.q) v z + momentum (c • a.p) v z =
      c • (position a.q v z + momentum a.p v z)
    simp only [position_apply,momentum_apply,map_smul,smul_dot,Complex.ofReal_mul,Complex.real_smul]
    ring

def complexOp (l : ℕ) : CPhase l →ₗ[ℂ] Module.End ℂ (Model l) where
  toFun z := realOp l (realPart z) + I • realOp l (imaginary z)
  map_add' x y := by simp only [map_add,smul_add]; abel
  map_smul' a x := by
    simp only [Symplectic.real_smul,imag_smul,map_sub,map_add,map_smul,RingHom.id_apply,
      ← Complex.coe_smul,smul_add,smul_smul]
    rw [← Complex.re_add_im a]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
      Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,add_smul,
      mul_comm I,add_mul,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_smul]
    abel

def op (F : Adapted C l) : E →ₗ[ℂ] Module.End ℂ (Model l) :=
  (complexOp l).comp F.e.symm.toLinearMap

theorem op_vec (F : Adapted C l) (x : Phase l) :
    op F (F.vec x) = (generator (Symplectic.point x 0).q (Symplectic.point x 0).p).toLinearMap := by
  simp only [op,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Adapted.vec,
    LinearEquiv.symm_apply_apply,complexOp,LinearMap.coe_mk,AddHom.coe_mk,realPart_inc,
    imaginary_inc,map_zero,smul_zero,add_zero]
  rfl

theorem split_vec (F : Adapted C l) (w : E) :
    ∃ x y, w = F.vec x + I • F.vec y := by
  obtain ⟨z,rfl⟩ := F.e.surjective w
  exact ⟨realPart z,imaginary z,by rw [Adapted.vec,Adapted.vec,← map_smul,← map_add,Symplectic.split]⟩

theorem symp_vec (F : Adapted C l) (hd : C.d = -1) (x y : Phase l) :
    C.B (F.vec x) (F.vec y) = (⟪turn l x,y⟫_ℝ : ℂ) := by
  rw [F.inner,F.vec_turn,ClassicalSpace.h,map_neg,C.L_sq,hd,neg_one_smul,neg_neg,F.fixed]
  apply (Complex.conj_eq_iff_re.mp _).symm
  rw [← C.B_J,F.fixed,F.fixed]

theorem symp_dot (x y : Phase l) :
    ⟪turn l x,y⟫_ℝ = dot (Symplectic.point y 0).p (Symplectic.point x 0).q - dot (Symplectic.point x 0).p (Symplectic.point y 0).q := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool,turn_p,turn_q,
    Real.inner_apply,dot,Symplectic.point,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem kills (F : Adapted C l) {w : E} (hw : C.L w = -I • w) :
    op F w (Vacuum.vector l) = 0 := by
  have he (x : Phase l) : op F (F.vec x) (Vacuum.vector l) +
      I • op F (C.L (F.vec x)) (Vacuum.vector l) = 0 := by
    rw [← neg_eq_iff_eq_neg.mpr (F.vec_turn x),map_neg,LinearMap.neg_apply,smul_neg,
      ← sub_eq_add_neg,op_vec,op_vec]
    exact generator_vacuum _ _
  have hk : op F w (Vacuum.vector l) + I • op F (C.L w) (Vacuum.vector l) = 0 := by
    obtain ⟨x,y,rfl⟩ := split_vec F w
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
    rw [add_add_add_comm,he,← smul_add,he,smul_zero,zero_add]
  rw [hw,map_smul,LinearMap.smul_apply,smul_smul,mul_neg,Complex.I_mul_I,
    neg_neg,one_smul,← two_smul ℂ] at hk
  exact (smul_eq_zero.mp hk).resolve_left two_ne_zero

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
