import CombUnipotent.Analysis.QuaternionFourANKernel

/-! # Continuous readout of the diagonal and shear parameters -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt

abbrev Axis := ℝ × ℝ
def torus (t : Axis) := a ![t.1,t.2]

theorem torus_cont : Continuous torus := by
  unfold torus
  apply a_cont.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem torus_add (t u : Axis) : torus (t+u) = torus t * torus u := by
  simp only [torus,a,Matrix.cons_val_zero,Matrix.cons_val_one,Prod.fst_add,Prod.snd_add,
    ← block_mul,Prod.mk_mul_mk,QMat.orth.a_mul]

theorem torus_zero : torus 0 = 1 := by
  have h := torus_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem torus_inv (t : Axis) : (torus t)⁻¹ = torus (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← torus_add,add_neg_cancel,torus_zero]

theorem torus_shape (t : Axis) : Shape (torus t) (exp t.1) (exp t.2) 0 := by
  refine ⟨exp_pos _,exp_pos _,?_,?_⟩
  · change act (torus t) E = _
    simp [torus,act_a,E,fstVec]
  · change act (torus t) U = _
    rw [spaceForm.R_zero,zero_add]
    simp [torus,act_a,U,fstVec]

def upper (t : Axis) (q : Quat) := shear q * torus t

theorem upper_shape (t : Axis) (q : Quat) :
    Shape (upper t q) (exp t.1) (exp t.2) (exp t.2 • q) := by
  simpa only [upper,one_mul,smul_zero,zero_add] using (shear_shape q).mul (torus_shape t)

def axisRead (g : G) : Axis := (log (first g),log (second g))
def shearRead (g : G) := (second g)⁻¹ • extra g
def shiftRead (g : G) := readHerm (g * (upper (axisRead g) (shearRead g))⁻¹)

theorem axisRead_cont : Continuous axisRead :=
  (first_cont.log fun g ↦ (first_pos g).ne').prodMk (second_cont.log fun g ↦ (second_pos g).ne')

theorem shearRead_cont : Continuous shearRead :=
  (second_cont.inv₀ fun g ↦ (second_pos g).ne').smul extra_cont

theorem shiftRead_cont : Continuous shiftRead :=
  readHerm_cont.comp (continuous_id'.mul
    (((shear_cont.comp shearRead_cont).mul (torus_cont.comp axisRead_cont)).inv))

theorem normal_shape (g : G) (h : g ∈ B) :
    Shape g (exp (axisRead g).1) (exp (axisRead g).2) (exp (axisRead g).2 • shearRead g) := by
  simp only [axisRead,shearRead,exp_log (first_pos g),exp_log (second_pos g),
    smul_smul,mul_inv_cancel₀ (second_pos g).ne',one_smul]
  exact shape ⟨g,h⟩

theorem read_eq {g : G} {t : Axis} {q : Quat}
    (h : Shape g (exp t.1) (exp t.2) (exp t.2 • q)) :
    axisRead g = t ∧ shearRead g = q := by
  simp only [axisRead,shearRead,h.read.1,h.read.2.1,h.read.2.2,log_exp,smul_smul,
    inv_mul_cancel₀ (exp_pos _).ne',one_smul,and_self]

theorem same_shape {g h : G} {r s : ℝ} {q : Quat}
    (u : Shape g r s q) (v : Shape h r s q) : Shape (g*h⁻¹) 1 1 0 := by
  have a := u.mul v.inv
  rw [mul_inv_cancel₀ u.pos₁.ne',mul_inv_cancel₀ u.pos₂.ne',smul_smul,mul_neg,
    mul_comm r,mul_assoc,inv_mul_cancel₀ u.pos₁.ne',mul_one,neg_smul,neg_add_cancel] at a
  exact a

theorem reconstruct (b : B) : b.val = shift (shiftRead b.val) * upper (axisRead b.val) (shearRead b.val) := by
  rw [← mul_inv_eq_iff_eq_mul]
  exact kernel_eq (same_shape (normal_shape _ b.property) (upper_shape _ _))

theorem read_upper (t : Axis) (q : Quat) (z : Herm) :
    axisRead (shift z * upper t q) = t ∧ shearRead (shift z * upper t q) = q ∧
      shiftRead (shift z * upper t q) = z := by
  have h := (shift_shape z).mul (upper_shape t q)
  rw [one_mul,one_mul,one_smul,smul_zero,add_zero] at h
  obtain ⟨ht,hq⟩ := read_eq h
  exact ⟨ht,hq,by rw [shiftRead,ht,hq,mul_inv_cancel_right,readHerm_shift]⟩

theorem read_mul (t : Axis) (q : Quat) (b : B) :
    axisRead (upper t q * b.val) = t + axisRead b.val ∧
      shearRead (upper t q * b.val) = q + exp (t.1-t.2) • shearRead b.val := by
  let u := axisRead b.val
  let p := shearRead b.val
  have he : exp (t.1 + u.1) = exp t.1 * exp u.1 := exp_add _ _
  have hf : exp (t.2 + u.2) = exp t.2 * exp u.2 := exp_add _ _
  have hg : exp (t.2 + u.2) • (q + exp (t.1-t.2) • p) =
      exp t.1 • (exp u.2 • p) + exp u.2 • (exp t.2 • q) := by
    rw [smul_add,smul_smul,smul_smul,smul_smul,← exp_add,← exp_add,← exp_add,
      show t.2 + u.2 + (t.1 - t.2) = t.1 + u.2 by ring,add_comm u.2,add_comm]
  apply read_eq
  change Shape _ (exp (t.1 + u.1)) (exp (t.2 + u.2)) (exp (t.2 + u.2) • (q + exp (t.1-t.2) • p))
  rw [hg,he,hf]
  exact (upper_shape t q).mul (normal_shape _ b.property)

end BMSZ.Analysis.Principal.Model.QFour.AN
