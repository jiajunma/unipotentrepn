import CombUnipotent.Analysis.QuaternionFourANSplit

/-! # Quaternionic root subgroups of the triangular factor -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt
open QMat (H pack)
open scoped InnerProductSpace

def left (q : Quat) (x : H) := pack.symm (mul q (pack x))

theorem left_cont (x : H) : Continuous (fun q ↦ left q x) := by
  unfold left mul
  fun_prop

theorem adj_cont : Continuous adj := by unfold adj; fun_prop

theorem left_adj (q : Quat) (x y : H) : ⟪left q x,y⟫_ℝ = ⟪x,left (adj q) y⟫_ℝ := by
  rw [QMat.dot_one,QMat.dot_one,left,left,pack.apply_symm_apply,pack.apply_symm_apply,
    adj_mul,mul_assoc']

theorem left_add (q : Quat) (x y : H) : left q (x+y) = left q x + left q y := by
  rw [left,map_add,mul_add_right,map_add]
  rfl

theorem add_left (q p : Quat) (x : H) : left (q+p) x = left q x + left p x := by
  rw [left,mul_add_left,map_add]
  rfl

theorem left_smul (q : Quat) (t : ℝ) (x : H) : left q (t • x) = t • left q x := by
  rw [left,map_smul,mul_smul_right,map_smul]
  rfl

theorem smul_left (t : ℝ) (q : Quat) (x : H) : left (t • q) x = t • left q x := by
  rw [left,mul_smul_left,map_smul]
  rfl

theorem zero_left (x : H) : left 0 x = 0 := by rw [left,QMat.zero_mul,map_zero]

theorem left_zero (q : Quat) : left q 0 = 0 := by rw [left,map_zero,QMat.mul_zero,map_zero]

theorem left_e (q : Quat) : left q (pack.symm e) = pack.symm q := by
  rw [left,pack.apply_symm_apply,mul_e]

def shearOp (q : Quat) : Space →ₗ[ℝ] Space where
  toFun x := ((x.1.1 + left q x.2.1,x.1.2),(x.2.1,x.2.2 - left (adj q) x.1.2))
  map_add' := by
    intros x y
    simp only [Prod.fst_add,Prod.snd_add,left_add,Prod.mk_add_mk]
    congr 2 <;> abel
  map_smul' := by intros t x; simp [left_smul,smul_sub]

theorem shearOp_apply (q : Quat) (x : Space) :
    shearOp q x = ((x.1.1 + left q x.2.1,x.1.2),(x.2.1,x.2.2 - left (adj q) x.1.2)) := rfl

theorem shearOp_add (q p : Quat) (x : Space) :
    shearOp (q+p) x = shearOp q (shearOp p x) := by
  simp only [shearOp_apply,adj_add,add_left]
  congr 2 <;> abel

theorem shearOp_zero (x : Space) : shearOp 0 x = x := by
  simp only [shearOp_apply,QMat.adj_zero,zero_left,add_zero,sub_zero]

def shear (q : Quat) : G :=
  ⟨((shearOp q).toContinuousLinearMap,(shearOp (-q)).toContinuousLinearMap),by
    constructor
    · intro x
      change shearOp (-q) (shearOp q x) = x
      rw [← shearOp_add,neg_add_cancel,shearOp_zero]
    · intro x
      change shearOp q (shearOp (-q) x) = x
      rw [← shearOp_add,add_neg_cancel,shearOp_zero]
    · intro x y
      change dot (shearOp q x) (J (shearOp q y)) = dot x (J y)
      simp only [dot,QMat.dot,J,J₂,shearOp_apply,inner_add_left,inner_neg_right,inner_add_right,
        inner_sub_right,inner_sub_left,left_adj,QMat.adj_adj]
      rw [← left_adj q _ y.1.2]
      ring
    · intro z x
      change shearOp q (right z x) = right z (shearOp q x)
      have hm (u v w : Quat) : mul (u-v) w = mul u w - mul v w := by
        rw [sub_eq_add_neg,mul_add_left,mul_neg_left,sub_eq_add_neg]
      simp only [right,right₂,shearOp_apply,left,pack.apply_symm_apply,map_add,map_sub,
        mul_add_left,hm,mul_assoc']⟩

theorem act_shear (q : Quat) (x : Space) : act (shear q) x = shearOp q x := rfl

theorem shear_add (q p : Quat) : shear (q+p) = shear q * shear p :=
  act_ext (shearOp_add q p)

theorem shear_zero : shear 0 = 1 := act_ext shearOp_zero

theorem shear_shape (q : Quat) : Shape (shear q) 1 1 q := by
  refine ⟨zero_lt_one,zero_lt_one,?_,?_⟩
  · change shearOp q E = _
    simp [shearOp_apply,E,fstVec,left_zero]
  · change shearOp q U = right q E + _
    simp [shearOp_apply,U,E,fstVec,left_zero,left_e,right,right₂,QMat.zero_mul,QMat.e_mul]

theorem shear_cont : Continuous shear := by
  have hh : Continuous (fun q ↦ (shearOp q).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro x
    change Continuous fun q ↦ shearOp q x
    simp only [shearOp_apply]
    exact ((continuous_const.add (left_cont _)).prodMk continuous_const).prodMk
      (continuous_const.prodMk (continuous_const.sub ((left_cont _).comp adj_cont)))
  exact (hh.prodMk (hh.comp continuous_neg)).subtype_mk _

abbrev Herm := ℝ × ℝ × Quat

def shiftOp (p : Herm) : Space →ₗ[ℝ] Space where
  toFun x := ((x.1.1 + p.1 • x.1.2 + left p.2.2 x.2.2,x.1.2),
              (x.2.1 + p.2.1 • x.2.2 + left (adj p.2.2) x.1.2,x.2.2))
  map_add' := by
    intros x y
    simp only [Prod.fst_add,Prod.snd_add,left_add,Prod.mk_add_mk,smul_add]
    congr 2 <;> abel
  map_smul' := by
    intros t x
    simp only [Prod.smul_fst,Prod.smul_snd,left_smul,RingHom.id_apply,Prod.smul_mk,
      smul_add,smul_comm t p.1,smul_comm t p.2.1]

theorem shiftOp_apply (p : Herm) (x : Space) :
    shiftOp p x = ((x.1.1 + p.1 • x.1.2 + left p.2.2 x.2.2,x.1.2),
        (x.2.1 + p.2.1 • x.2.2 + left (adj p.2.2) x.1.2,x.2.2)) := rfl

theorem shiftOp_add (p q : Herm) (x : Space) :
    shiftOp (p+q) x = shiftOp p (shiftOp q x) := by
  simp only [shiftOp_apply,Prod.fst_add,Prod.snd_add,add_smul,adj_add,add_left]
  congr 2 <;> abel

theorem shiftOp_zero (x : Space) : shiftOp 0 x = x := by
  simp [shiftOp_apply,QMat.adj_zero,zero_left]

def shift (p : Herm) : G :=
  ⟨((shiftOp p).toContinuousLinearMap,(shiftOp (-p)).toContinuousLinearMap),by
    constructor
    · intro x
      change shiftOp (-p) (shiftOp p x) = x
      rw [← shiftOp_add,neg_add_cancel,shiftOp_zero]
    · intro x
      change shiftOp p (shiftOp (-p) x) = x
      rw [← shiftOp_add,add_neg_cancel,shiftOp_zero]
    · intro x y
      change dot (shiftOp p x) (J (shiftOp p y)) = dot x (J y)
      simp only [dot,QMat.dot,J,J₂,shiftOp_apply,inner_add_left,inner_neg_right,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,left_adj,QMat.adj_adj]
      ring
    · intro z x
      change shiftOp p (right z x) = right z (shiftOp p x)
      simp only [right,right₂,shiftOp_apply,left,pack.apply_symm_apply,map_add,map_smul,
        mul_add_left,mul_smul_left,mul_assoc']⟩

theorem act_shift (p : Herm) (x : Space) : act (shift p) x = shiftOp p x := rfl

theorem shift_add (p q : Herm) : shift (p+q) = shift p * shift q :=
  act_ext (shiftOp_add p q)

theorem shift_zero : shift 0 = 1 := act_ext shiftOp_zero

theorem shift_shape (p : Herm) : Shape (shift p) 1 1 0 := by
  refine ⟨zero_lt_one,zero_lt_one,?_,?_⟩
  · change shiftOp p E = _
    simp [shiftOp_apply,E,fstVec,left_zero]
  · change shiftOp p U = _
    rw [spaceForm.R_zero]
    simp [shiftOp_apply,U,fstVec,left_zero]

theorem shift_cont : Continuous shift := by
  have hh : Continuous (fun p ↦ (shiftOp p).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro x
    change Continuous fun p ↦ shiftOp p x
    simp only [shiftOp_apply]
    have c : Continuous fun p : Herm ↦ p.2.2 := continuous_snd.snd
    exact (((continuous_const.add (continuous_fst.smul continuous_const)).add
        ((left_cont _).comp c)).prodMk continuous_const).prodMk
      (((continuous_const.add (continuous_snd.fst.smul continuous_const)).add
        ((left_cont _).comp (adj_cont.comp c))).prodMk continuous_const)
  exact (hh.prodMk (hh.comp continuous_neg)).subtype_mk _

end BMSZ.Analysis.Principal.Model.QFour.AN
