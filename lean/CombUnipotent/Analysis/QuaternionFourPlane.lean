import CombUnipotent.Analysis.QuaternionFourBlock
import CombUnipotent.Analysis.QuaternionFourUnitary

/-! # Quaternionic coordinates of the skew space and of its residual plane -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real
open QMat (Ostar Column pack)

def pair (u v : Column) : Quat :=
  mul (adj (pack u.1)) (pack v.1) + mul (adj (pack u.2)) (pack v.2)

def form (x y : Space) := pair x.1 y.1 + pair x.2 y.2

theorem pair_real (x y : Column) : (pair x y).1.re = QMat.dot x y := by
  simp only [pair,Prod.fst_add,Complex.add_re,QMat.dot,QMat.dot_one]

theorem pair_flip (x y : Column) : pair y x = adj (pair x y) := by
  simp only [pair,adj_add,adj_mul,QMat.adj_adj]

theorem pair_J (x y : Column) : pair (J₂ x) (J₂ y) = pair x y := by
  have h (z : Quat) : adj (-z) = -adj z := by simp [adj]
  have hn (z q : Quat) : mul z (-q) = -mul z q := by
    simpa only [neg_one_smul] using mul_smul_right (-1) z q
  simp only [pair,J₂,map_neg,h,mul_neg_left,hn,neg_neg,add_comm]

def spaceForm : Hermitian datum where
  h := form
  re x y := by
    change (form x y).1.re = dot x y
    simp only [dot,form,Prod.fst_add,Complex.add_re,pair_real]
  flip x y := by rw [form,form,pair_flip y.1,pair_flip y.2,adj_add,QMat.adj_adj,QMat.adj_adj]
  add x y z := by
    simp only [form,pair,Prod.fst_add,Prod.snd_add,map_add,mul_add_right]
    abel
  smul x y t := by simp only [form,pair,Prod.smul_fst,Prod.smul_snd,map_smul,mul_smul_right,smul_add]
  right x y q := by
    change form x (right q y) = _
    simp only [form,right,right₂,pair,ContinuousLinearEquiv.apply_symm_apply,mul_add_left,
      mul_assoc']
  iso x y := by
    change form (J x) (J y) = _
    simp only [form,J,pair_J]

def fstVec : Column := (pack.symm e,0)
def sndVec : Column := (0,pack.symm e)
def E : Space := (fstVec,0)
def F : Space := (sndVec,0)

theorem J_E : J E = -F := by simp [J,J₂,E,F,fstVec,sndVec]
theorem J_F : J F = E := by simp [J,J₂,E,F,fstVec,sndVec]

theorem form_E (x : Space) : form E x = pack x.1.1 := by
  simp [form,E,fstVec,pair,QMat.adj_e,QMat.adj_zero,QMat.e_mul,QMat.zero_mul]

theorem form_F (x : Space) : form F x = pack x.1.2 := by
  simp [form,F,sndVec,pair,QMat.adj_e,QMat.adj_zero,QMat.e_mul,QMat.zero_mul]

theorem dot_E : datum.dot E E = 1 := by
  rw [← spaceForm.re]
  change (form E E).1.re = 1
  rw [form_E]
  simp [E,fstVec,e]

theorem null_E : spaceForm.h E (datum.J E) = 0 := by
  change form E (J E) = 0
  rw [form_E]
  simp [J,J₂,E,fstVec]

theorem plane_expand (x : Column) :
    right₂ (pack x.1) fstVec + right₂ (pack x.2) sndVec = x := by
  simp [right₂,fstVec,sndVec,QMat.zero_mul,QMat.e_mul]

theorem right₂_zero (q : Quat) : right₂ q 0 = 0 := by simp [right₂,QMat.zero_mul]

theorem first_expand (x : Column) :
    right (pack x.1) E + right (pack x.2) F = (x,0) := by
  rw [right,right,E,F,Prod.mk_add_mk,plane_expand,right₂_zero,zero_add,right₂_zero]

theorem second_expand (x : Column) :
    right (pack x.1) (0,fstVec) + right (pack x.2) (0,sndVec) = ((0:Column),x) := by
  rw [right,right,Prod.mk_add_mk,plane_expand,right₂_zero,zero_add,right₂_zero]

def read (x y : Column) : QMat.Mat :=
  ((pack x.1,pack y.1),(pack x.2,pack y.2))

theorem read_apply (x y z : Column) :
    QMat.applyM (read x y) z = right₂ (pack z.1) x + right₂ (pack z.2) y := by
  simp only [read,QMat.applyM,right₂,map_add,Prod.mk_add_mk]

theorem read_columns (M : QMat.Mat) :
    read (QMat.applyM M fstVec) (QMat.applyM M sndVec) = M := by
  simp [read,QMat.applyM,fstVec,sndVec,mul_e,QMat.mul_zero]

theorem mat_ext {M N : QMat.Mat} (he : ∀ x, QMat.applyM M x = QMat.applyM N x) : M = N := by
  rw [← read_columns M,he,he,read_columns]

theorem block_injective : Function.Injective block := by
  intro g h e
  have h₁ (x : Column) := congrArg (fun y ↦ act y (x,0)) e
  have h₂ (x : Column) := congrArg (fun y ↦ act y (0,x)) e
  exact Prod.ext (Subtype.ext (mat_ext (fun x ↦ congrArg Prod.fst (h₁ x))))
    (Subtype.ext (mat_ext (fun x ↦ congrArg Prod.snd (h₂ x))))

end BMSZ.Analysis.Principal.Model.QFour
