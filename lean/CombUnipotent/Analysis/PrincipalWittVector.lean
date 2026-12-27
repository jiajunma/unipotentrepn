import CombUnipotent.Analysis.PrincipalWittConcrete

/-!
# The linear quaternionic column action in real coordinates
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt

abbrev H := EuclideanSpace ℝ (Fin 4)

def pack : H ≃L[ℝ] Quat :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun v := (⟨v 0,v 1⟩,⟨v 2,v 3⟩)
    invFun q := WithLp.toLp 2 ![q.1.re,q.1.im,q.2.re,q.2.im]
    left_inv v := by ext i; fin_cases i <;> rfl
    right_inv q := rfl
    map_add' x y := by apply Prod.ext <;> apply Complex.ext <;> simp
    map_smul' c x := by apply Prod.ext <;> apply Complex.ext <;> simp
  }

theorem pack_eq (v : H) : pack v = (⟨v 0,v 1⟩,⟨v 2,v 3⟩) := rfl
theorem pack_inv (q : Quat) : pack.symm q = WithLp.toLp 2 ![q.1.re,q.1.im,q.2.re,q.2.im] := rfl

abbrev Column := H × H

def applyM (A : Mat) (x : Column) : Column :=
  (pack.symm (mul A.1.1 (pack x.1) + mul A.1.2 (pack x.2)),
   pack.symm (mul A.2.1 (pack x.1) + mul A.2.2 (pack x.2)))

theorem applyM_prod (A B : Mat) (x : Column) :
    applyM (prod A B) x = applyM A (applyM B x) := by
  simp only [prod,applyM,ContinuousLinearEquiv.apply_symm_apply,mul_add_left,
    mul_add_right,mul_assoc']
  congr 2 <;> abel

theorem applyM_unit (x : Column) : applyM unit x = x := by
  simp [unit,applyM,e_mul,zero_mul]

theorem applyM_add (A : Mat) (x y : Column) :
    applyM A (x+y) = applyM A x + applyM A y := by
  simp only [applyM,Prod.fst_add,Prod.snd_add,map_add,mul_add_right,Prod.mk_add_mk]
  congr 1 <;> abel

theorem applyM_smul (A : Mat) (c : ℝ) (x : Column) :
    applyM A (c • x) = c • applyM A x := by
  simp only [applyM,Prod.smul_fst,Prod.smul_snd,map_smul,mul_smul_right,← smul_add,Prod.smul_mk]

theorem applyM_cont : Continuous (fun p : Mat × Column ↦ applyM p.1 p.2) := by
  unfold applyM mul
  fun_prop

variable {s : Form}

def act (g : Iso s) : Column ≃L[ℝ] Column :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := applyM g.val
    invFun := applyM (s.reverse g.val)
    left_inv x := by rw [← applyM_prod,g.property.rev_mul,applyM_unit]
    right_inv x := by rw [← applyM_prod,g.property.mul_rev,applyM_unit]
    map_add' := applyM_add g.val
    map_smul' := applyM_smul g.val
  }

theorem act_eq (g : Iso s) (x : Column) : act g x = applyM g.val x := rfl

theorem act_one (x : Column) : act (1 : Iso s) x = x := applyM_unit x

theorem act_mul (g h : Iso s) (x : Column) : act (g*h) x = act g (act h x) :=
  applyM_prod _ _ _

theorem act_inv (g : Iso s) : act g⁻¹ = (act g).symm :=
  ContinuousLinearEquiv.ext rfl

theorem act_cont (s : Form) : Continuous (fun p : Iso s × Column ↦ act p.1 p.2) := by
  simp only [act_eq]
  unfold applyM mul
  fun_prop

theorem act_a (s : Form) (t : ℝ) (x : Column) :
    act ((matrices s).plane.a t) x = (exp t • x.1,exp (-t) • x.2) := by
  change applyM (s.axis.upper t 0) x = _
  simp [Axis.upper,applyM,zero_mul,center_mul]

end BMSZ.Analysis.Principal.Model.QMat
