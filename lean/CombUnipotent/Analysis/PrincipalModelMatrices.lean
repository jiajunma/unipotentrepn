import CombUnipotent.Analysis.PrincipalModelWitt
import CombUnipotent.Analysis.PrincipalModelAN

/-!
# Recovering AN and its height from the matrices in a Witt frame
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open MeasureTheory Real BMSZ.Analysis.Positive

def last : Space := (0,0,e)
def read (v : Space) : RootSpace := ((-log v.2.2.1.re,v.2.1),v.2.2.1.re*v.1.1.re)

theorem mul_e (x : Quat) : mul x e = x := by simp [mul,e]

theorem upper_re (x : Quat) (z : ℝ) : (upper x z).1.re = z := by
  have h := congrArg (fun a : Quat ↦ a.1.re) (adj_skew x x)
  simp [adj] at h
  have h' : (skew x x).1.re = 0 := by linarith
  simp [upper,center,h']

theorem image_last (t : ℝ) (x : Quat) (z : ℝ) :
    diagonal t (n x z last) = (exp t • upper x z,x,exp (-t) • e) := by
  have h : skew x 0 = 0 := by simp [skew,mul]
  simp [diagonal,n,last,h,mul_e]

theorem recover (t : ℝ) (x : Quat) (z : ℝ) :
    read (diagonal t (n x z last)) = ((t,x),z) := by
  rw [image_last]
  simp only [read,e,Prod.smul_fst,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one,
    log_exp,neg_neg,upper_re,← _root_.mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}

/-- The matrix data. Faithfulness is needed only on AN. No multiplication
law, inverse chart, modular character or height is assumed. -/
structure Matrices (B K : Subgroup G) extends ANCoordinates B K where
  act : G →* (Space →ₗ[ℝ] Space)
  compact : ∀ (k : K) x, energy (act k x) = energy x
  faithful : Function.Injective (fun b : B ↦ act b)
  orbit : Continuous (fun b : B ↦ act b last)
  param : RootSpace → B
  onto : Function.Surjective param
  cont : Continuous param
  matrix : ∀ t x z v, act (param ((t,x),z)) v = diagonal t (n x z v)

namespace Matrices
variable (A : Matrices B K)

def decode (b : B) := read (A.act b last)

theorem decode_param (p : RootSpace) : A.decode (A.param p) = p := by
  unfold decode
  rw [A.matrix]
  exact recover _ _ _

theorem param_decode (b : B) : A.param (A.decode b) = b := by
  obtain ⟨p,rfl⟩ := A.onto b
  rw [A.decode_param]

theorem cont_decode : Continuous A.decode := by
  have h : Continuous (fun b : B ↦ (A.act b last).2.2.1.re) :=
    Complex.continuous_re.comp A.orbit.snd.snd.fst
  have hn (b : B) : (A.act b last).2.2.1.re ≠ 0 := by
    obtain ⟨⟨⟨t,x⟩,z⟩,rfl⟩ := A.onto b
    rw [A.matrix,image_last]
    simp only [e,Prod.smul_fst,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
    exact (exp_pos _).ne'
  exact ((h.log hn).neg.prodMk A.orbit.snd.fst).prodMk
    (h.mul (Complex.continuous_re.comp A.orbit.fst.fst))

def chart : RootSpace ≃ₜ B where
  toFun := A.param
  invFun := A.decode
  left_inv := A.decode_param
  right_inv := A.param_decode
  continuous_toFun := A.cont
  continuous_invFun := A.cont_decode

theorem product (t : ℝ) (x : Quat) (z s : ℝ) (y : Quat) (w : ℝ) :
    A.param ((t,x),z) * A.param ((s,y),w) =
      A.param ((t+s, exp (-s) • x+y),exp (-(2*s))*z + shear (exp (-s) • x) y + w) := by
  apply A.faithful
  apply LinearMap.ext
  intro v
  simp only [Subgroup.coe_mul,map_mul,mul_apply_eq_comp,A.matrix,multiply]

def frame : Frame B K where
  toANCoordinates := A.toANCoordinates
  act := A.act
  a t := A.param ((t,0),0)
  cont_a := continuous_subtypeVal.comp
    (A.cont.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  torus t v := by rw [A.matrix,zero]
  compact := A.compact
  u b := (A.decode b).1.1
  cont_u := A.cont_decode.fst.fst
  line b q := by
    obtain ⟨⟨⟨t,x⟩,z⟩,rfl⟩ := A.onto b
    rw [A.matrix,A.decode_param,first_fixed]
    simp [diagonal,first]

def roots : Roots A.frame where
  an := A.chart
  shear := shear
  cont := continuous_shear
  coord p := congrArg (fun x : RootSpace ↦ x.1.1) (A.decode_param p)
  mul := A.product

theorem preserves (b : B) (u v : Space) :
    form (A.act b u) (A.act b v) = form u v := by
  obtain ⟨⟨⟨t,x⟩,z⟩,rfl⟩ := A.onto b
  rw [A.matrix,A.matrix,preserves_diag,preserves_n]

end Matrices
end BMSZ.Analysis.Principal.Model.Witt
