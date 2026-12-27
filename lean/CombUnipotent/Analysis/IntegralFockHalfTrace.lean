import CombUnipotent.Analysis.IntegralFockHalfBlock

/-! # Vacuum contraction of the Weyl differential at an arbitrary implementer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg Quantization
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
  (D : Adapted C l) (hd : C.d = -1) (he : C.ε = -1)

include hd in
theorem kills_minus {x : E} (hx : C.S x = -x) :
    op D x (Vacuum.vector l) = 0 := by
  apply kills
  rw [C.L_eq_phase_S,hx,smul_neg,neg_smul]
  norm_num [ClassicalSpace.phase,hd]

include hd he in
theorem kills_plus {x : E} (hx : C.S x = x) (u : Model l) :
    pairCLM (Vacuum.vector l) (op D x u) = 0 := by
  have h : C.S (C.J x) = -C.J x := by
    have h' := C.J_S x
    rw [hx,hd,neg_one_smul] at h'
    exact (neg_eq_iff_eq_neg.mpr h').symm
  have e := adjoint D (C.J x) u (Vacuum.vector l)
  rw [kills_minus D hd h,C.J_sq,he,hd,neg_one_mul,neg_neg,one_smul] at e
  rw [pairCLM_apply,← neg_eq_zero]
  exact e.symm.trans (by simp [pairing_wave])

variable [FiniteDimensional ℂ E] (g : C.realGroup) (U : Implementer l)
  (hu : ∀ x z, U.sym (Symplectic.point x z) = Symplectic.point (D.act g x) z)

include hd he hu in
theorem read_op (x : E) (v : Model l) :
    pairCLM (Vacuum.vector l) (U.op (op D x v)) =
      pairCLM (Vacuum.vector l) (U.op (op D (read g x) v)) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,← LinearMap.sub_apply,← map_sub]
  have h : U.op (op D (x - read g x) v) = op D (g.val (x - read g x)) (U.op v) :=
    DFunLike.congr_fun (covariance D g U hu _) _
  rw [h,kills_plus D hd he (residue g x)]

include hd he hu in
theorem contraction (x y : E) :
    pairCLM (Vacuum.vector l) (U.op (op D x (op D y (Vacuum.vector l)))) =
      (2*I*C.B (read g x) y) * U.value := by
  have h := DFunLike.congr_fun (ccr D hd (read g x) y) (Vacuum.vector l)
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    kills_minus D hd (read_minus ..),map_zero,sub_zero,LinearMap.smul_apply,
    one_apply_eq_self] at h
  rw [read_op D hd he g U hu,h,map_smul,map_smul,smul_eq_mul,pairCLM_apply]
  rfl

include hd he hu in
theorem trace (X : End ℂ E) :
    Heisenberg.pairing (U.op (quad D X (Vacuum.vector l))) (Vacuum.vector l) =
      -(LinearMap.trace ℂ E (read g * X) / 2) * U.value := by
  rw [← pairCLM_apply]
  simp only [quad,quantize,LinearMap.smul_apply,LinearMap.sum_apply,Quantization.block_apply,
    mul_apply_eq_comp,map_smul,map_sum,contraction D hd he g U hu,smul_eq_mul]
  rw [LinearMap.trace_eq_matrix_trace ℂ (base E),Matrix.trace]
  simp only [C.B_swap (mate C _),he,neg_one_mul,extract,Matrix.diag_apply,
    LinearMap.toMatrix_apply,mul_apply_eq_comp,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_neg_distrib]
  field_simp
  ring

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
