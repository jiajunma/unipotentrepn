import CombUnipotent.Analysis.QuaternionFourANRead
import CombUnipotent.Analysis.QuaternionFourANScale

/-! # Product coordinates and the diagonal conjugation law -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt BMSZ.Analysis.Positive

def params : (Axis × Quat × Herm) ≃ₜ B where
  toFun p := ⟨shift p.2.2 * upper p.1 p.2.1,_,_,_,(shift_shape _).mul (upper_shape _ _)⟩
  invFun b := (axisRead b.val,shearRead b.val,shiftRead b.val)
  left_inv p := by
    obtain ⟨ht,hq,hz⟩ := read_upper p.1 p.2.1 p.2.2
    change (axisRead (shift p.2.2 * upper p.1 p.2.1),shearRead (shift p.2.2 * upper p.1 p.2.1),
      shiftRead (shift p.2.2 * upper p.1 p.2.1)) = p
    rw [ht,hq,hz]
  right_inv b := Subtype.ext (reconstruct b).symm
  continuous_toFun := ((shift_cont.comp continuous_snd.snd).mul
    ((shear_cont.comp continuous_snd.fst).mul (torus_cont.comp continuous_fst))).subtype_mk _
  continuous_invFun := (axisRead_cont.prodMk
    (shearRead_cont.prodMk shiftRead_cont)).comp continuous_subtypeVal

theorem params_val (t : Axis) (q : Quat) (z : Herm) :
    (params (t,q,z)).val = shift z * upper t q := rfl

def chart : RootChart B Axis Quat Herm where
  split := params
  right b := by
    refine ⟨axisRead b.val, fun t ↦ ⟨exp (t.1-t.2) • shearRead b.val, fun q ↦ ?_⟩⟩
    let c : B := ⟨upper t q * b.val,B.mul_mem ⟨_,_,_,upper_shape _ _⟩ b.property⟩
    have h : c.val = shift (shiftRead c.val) * upper (t + axisRead b.val)
        (q + exp (t.1-t.2) • shearRead b.val) := by
      have he : axisRead c.val = _ ∧ shearRead c.val = _ := read_mul t q b
      exact (reconstruct c).trans (by rw [he.1,he.2])
    refine ⟨shiftRead c.val,fun z ↦ Subtype.ext ?_⟩
    rw [Subgroup.coe_mul,params_val,params_val,shift_add,mul_assoc,mul_assoc]
    exact congrArg (shift z * ·) h

def A (t : Axis) : B := ⟨torus t,_,_,_,torus_shape t⟩
def N (q : Quat) : B := ⟨shear q,_,_,_,shear_shape q⟩
def Z (z : Herm) : B := ⟨shift z,_,_,_,shift_shape z⟩

def shearScale (t : Axis) (q : Quat) : Quat := exp (t.1-t.2) • q
def shiftScale (t : Axis) (z : Herm) : Herm :=
  (exp (2*t.1) * z.1,exp (2*t.2) * z.2.1,exp (t.1+t.2) • z.2.2)

theorem torus_shear (t : Axis) (q : Quat) :
    torus t * shear q = shear (shearScale t q) * torus t := by
  apply act_ext
  intro x
  simp only [torus,act_mul,act_a,Matrix.cons_val_zero,Matrix.cons_val_one,act_shear,
    shearOp_apply,shearScale,adj_smul,smul_add,smul_sub,smul_left,left_smul,
    smul_smul,← exp_add,show t.2+(t.1-t.2)=t.1 by ring,show -t.1+(t.1-t.2)= -t.2 by ring]

theorem torus_shift (t : Axis) (z : Herm) :
    torus t * shift z = shift (shiftScale t z) * torus t := by
  apply act_ext
  intro x
  have hh (s r : ℝ) : exp (2*s) * r * exp (-s) = exp s * r := by
    rw [mul_right_comm,← exp_add,show 2*s + -s = s by ring]
  simp only [torus,act_mul,act_a,Matrix.cons_val_zero,Matrix.cons_val_one,act_shift,
    shiftOp_apply,shiftScale,adj_smul,smul_add,smul_left,left_smul,
    smul_smul,hh,← exp_add,show -t.2+(t.1+t.2)=t.1 by ring,show -t.1+(t.1+t.2)=t.2 by ring]

def dilation (t : Axis) : Axis × Quat × Herm → Axis × Quat × Herm :=
  Prod.map id (Prod.map (shearScale (-t)) (shiftScale (-t)))

theorem conjugate (t : Axis) (x : Axis × Quat × Herm) :
    (A t)⁻¹ * chart.split x * A t = chart.split (dilation t x) := by
  rcases x with ⟨u,q,z⟩
  apply Subtype.ext
  change (torus t)⁻¹ * (shift z * (shear q * torus u)) * torus t =
    shift (shiftScale (-t) z) * (shear (shearScale (-t) q) * torus u)
  rw [torus_inv,← mul_assoc,torus_shift]
  simp only [mul_assoc]
  rw [← mul_assoc (torus _),torus_shear,mul_assoc,← torus_add u,← torus_add,show -t+(u+t)=u by abel]

end BMSZ.Analysis.Principal.Model.QFour.AN
