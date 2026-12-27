import CombUnipotent.Analysis.PrincipalWittFrobenius
import CombUnipotent.Analysis.PrincipalWittThree

/-! # The upper triangular matrices as actual isometries -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real

def paramOp (p : RootSpace) : Datum.End Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ diagonal p.1.1 (n p.1.2 p.2 v)
    map_add' u v := by
      simp only [diagonal,n,Prod.fst_add,Prod.snd_add,skew_add_right,mul_add_right,smul_add,
        Prod.mk_add_mk]
      congr 1
      · abel
      · congr 1
        abel
    map_smul' a u := by
      simp only [diagonal,n,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,mul_smul_right,
        smul_add,skew_smul_right,RingHom.id_apply]
      rw [smul_comm (exp _),smul_comm (exp _),smul_comm (exp _),smul_comm (exp _)]
  }

theorem param_apply (p : RootSpace) (x : Space) :
    paramOp p x = diagonal p.1.1 (n p.1.2 p.2 x) := rfl

theorem param_one (v : Space) : paramOp ((0,0),0) v = v := by
  rw [param_apply,zero]
  simp [diagonal]

private theorem quat_cont {Y : Type*} [TopologicalSpace Y] {f g : Y → Quat}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun y ↦ mul (f y) (g y)) := by
  unfold mul
  fun_prop

private theorem skew_cont {Y : Type*} [TopologicalSpace Y] {f g : Y → Quat}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun y ↦ skew (f y) (g y)) := by
  unfold skew
  have hh : Continuous (fun y ↦ adj (f y)) :=
    (Complex.continuous_conj.comp hf.fst).prodMk hf.snd.neg
  exact quat_cont hh ((continuous_const (y := Complex.I)).smul hg)

private theorem upper_cont : Continuous (fun p : RootSpace ↦ upper p.1.2 p.2) := by
  unfold upper
  have h : Continuous (fun p : RootSpace ↦ center p.2) := by unfold center; fun_prop
  exact h.add ((continuous_const (y := (2:ℝ)⁻¹)).smul (skew_cont continuous_fst.snd continuous_fst.snd))

theorem param_cont : Continuous paramOp := by
  apply continuous_clm_apply.mpr
  intro y
  simp only [param_apply]
  unfold diagonal n
  exact (((continuous_fst.fst.rexp).smul
    ((continuous_const.add (skew_cont continuous_fst.snd continuous_const)).add
      (quat_cont upper_cont continuous_const))).prodMk
        ((continuous_const.add (quat_cont continuous_fst.snd continuous_const)).prodMk
          ((continuous_fst.fst.neg.rexp).smul continuous_const)))

theorem param_right (p : RootSpace) (q : Quat) (x : Space) :
    paramOp p (datum.R q x) = datum.R q (paramOp p x) := by
  change paramOp p (right q x) = right q (paramOp p x)
  simp [param_apply,right,diagonal,n,mul_assoc',mul_add_left,skew_mul,mul_smul_left]

def inverseParam (p : RootSpace) : RootSpace :=
  let y := exp (-(-p.1.1)) • p.1.2
  ((-p.1.1,-y),-(exp (-(2*(-p.1.1)))*p.2 + shear y (-y)))

theorem inverseParam_cont : Continuous inverseParam := by
  unfold inverseParam shear skew adj mul
  fun_prop

theorem param_inverse (p : RootSpace) (x : Space) :
    paramOp p (paramOp (inverseParam p) x) = x := by
  rw [param_apply,param_apply,multiply]
  simp only [inverseParam,add_neg_cancel]
  exact param_one x

theorem inverse_param (p : RootSpace) (x : Space) :
    paramOp (inverseParam p) (paramOp p x) = x := by
  have hs : Function.Surjective (paramOp p) := Function.RightInverse.surjective (param_inverse p)
  have hi : Function.Injective (paramOp p) :=
    (LinearMap.injective_iff_surjective (f := (paramOp p).toLinearMap)).mpr hs
  exact hi (param_inverse p (paramOp p x))

def param (p : RootSpace) : G :=
  ⟨(paramOp p,paramOp (inverseParam p)),by
    refine ⟨inverse_param p,param_inverse p,?_,param_right p⟩
    intro x y
    have he : form (paramOp p x) (paramOp p y) = form x y := by
      rw [param_apply,param_apply,preserves_diag,preserves_n]
    rw [← form_eq,← form_eq] at he
    exact congrArg (fun q : Quat ↦ q.1.re) he⟩

theorem matrix (p : RootSpace) (x : Space) :
    param p x = diagonal p.1.1 (n p.1.2 p.2 x) := rfl

theorem continuous_param : Continuous param :=
  (param_cont.prodMk (param_cont.comp inverseParam_cont)).subtype_mk _

def B : Subgroup G where
  carrier := Set.range param
  one_mem' := ⟨((0,0),0),datum.ext param_one⟩
  mul_mem' := by
    rintro _ _ ⟨⟨⟨t,x⟩,z⟩,rfl⟩ ⟨⟨⟨s,y⟩,w⟩,rfl⟩
    exact ⟨((t+s,exp (-s) • x+y),exp (-(2*s))*z+shear (exp (-s) • x) y+w),
      datum.ext fun v ↦ (multiply t s x y z w v).symm⟩
  inv_mem' := by
    rintro _ ⟨p,rfl⟩
    exact ⟨inverseParam p,datum.ext fun _ ↦ rfl⟩

def axis (t : ℝ) : G := param ((t,0),0)

theorem axis_apply (t : ℝ) (x : Space) : axis t x = diagonal t x := by rw [axis,matrix,zero]

theorem axis_one : axis 0 = 1 := datum.ext param_one

theorem axis_inverse (t : ℝ) : (axis t)⁻¹ = axis (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply datum.ext
  intro v
  rw [datum.mul_apply,axis_apply,axis_apply,diag_mul,add_neg_cancel]
  exact (axis_apply 0 v).symm.trans (by rw [axis_one,datum.one_apply])

end BMSZ.Analysis.Principal.Model.Witt.Three
