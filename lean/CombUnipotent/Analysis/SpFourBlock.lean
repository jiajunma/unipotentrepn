import CombUnipotent.Analysis.SpFour
import CombUnipotent.Analysis.PrincipalWittSingular

/-! # Standard subgroups and the split axis in the four-coordinate Witt model -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real
open QMat (Sp Column)

theorem J₂_eq (x : Column) :
    J₂ x = QMat.applyM QMat.Form.symplectic.axis.J x := by
  simp [J₂,QMat.Form.axis,QMat.imagAxis,QMat.Axis.J,QMat.applyM,
    QMat.zero_mul,QMat.e_mul]

theorem plane_skew (g : Sp) (x y : Column) :
    QMat.dot (QMat.act g x) (J₂ (QMat.act g y)) = QMat.dot x (J₂ y) := by
  rw [J₂_eq,J₂_eq,QMat.act_eq,QMat.act_eq,QMat.adjointM,← QMat.applyM_prod,
    ← QMat.applyM_prod,g.property.left]

theorem plane_comm (g : Sp) (q : Quat) (x : Column) :
    QMat.act g (right₂ q x) = right₂ q (QMat.act g x) := by
  simp only [QMat.act_eq,right₂,QFour.right₂,QMat.applyM,ContinuousLinearEquiv.apply_symm_apply,
    mul_add_left,mul_assoc']

def blockOp (g : Sp × Sp) : Space →L[ℝ] Space :=
  (QMat.act g.1).toContinuousLinearMap.prodMap (QMat.act g.2).toContinuousLinearMap

theorem blockOp_apply (g : Sp × Sp) (x : Space) :
    blockOp g x = (QMat.act g.1 x.1,QMat.act g.2 x.2) := rfl

theorem plane_cont (s : QMat.Form) (x : Column) :
    Continuous (fun g : QMat.Iso s ↦ QMat.act g x) := by
  have e := (QMat.act_cont s).comp (continuous_id'.prodMk (continuous_const (y := x)))
  exact e

theorem blockOp_cont : Continuous blockOp := by
  apply continuous_clm_apply.mpr
  intro x
  simp only [blockOp_apply]
  have e : Continuous fun g : Sp × Sp ↦ QMat.act g.1 x.1 :=
    (plane_cont .symplectic x.1).comp continuous_fst
  have h : Continuous fun g : Sp × Sp ↦ QMat.act g.2 x.2 :=
    (plane_cont .symplectic x.2).comp continuous_snd
  exact e.prodMk h

def block (g : Sp × Sp) : G :=
  ⟨(blockOp g,blockOp g⁻¹),by
    apply (good_iff _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro x
      simp only [blockOp_apply,Prod.fst_inv,Prod.snd_inv,← QMat.act_mul,inv_mul_cancel,QMat.act_one]
    · intro x
      simp only [blockOp_apply,Prod.fst_inv,Prod.snd_inv,← QMat.act_mul,mul_inv_cancel,QMat.act_one]
    · intro x y
      change dot (blockOp g x) (J (blockOp g y)) = dot x (J y)
      simp only [dot,QFour.dot,J,blockOp_apply,plane_skew]
    · intro q x
      change blockOp g (right q x) = right q (blockOp g x)
      simp only [right,QFour.right,blockOp_apply,plane_comm]⟩

theorem act_block (g : Sp × Sp) (x : Space) :
    act (block g) x = (QMat.act g.1 x.1,QMat.act g.2 x.2) := rfl

theorem block_one : block 1 = 1 := by
  apply act_ext
  intro x
  simp only [act_block,Prod.fst_one,Prod.snd_one,QMat.act_one,act_one]

theorem block_mul (g h : Sp × Sp) : block (g*h) = block g * block h := by
  apply act_ext
  intro x
  simp only [act_block,Prod.fst_mul,Prod.snd_mul,QMat.act_mul,act_mul]

def blockHom : (Sp × Sp) →* G := ⟨⟨block,block_one⟩,block_mul⟩

theorem block_cont : Continuous block :=
  (blockOp_cont.prodMk (blockOp_cont.comp continuous_inv)).subtype_mk _

theorem block_compact (k j : QMat.K .symplectic) : block (k.val,j.val) ∈ K := by
  intro x y
  change dot (act (block (k.val,j.val)) x) (act (block (k.val,j.val)) y) = dot x y
  simp only [dot,QFour.dot,act_block,QMat.dot_compact]

def a (t : Coord 2) := block (QMat.sp.a (t 0),QMat.sp.a (t 1))

theorem act_a (t : Coord 2) (x : Space) :
    act (a t) x = ((exp (t 0) • x.1.1,exp (-(t 0)) • x.1.2),
                   (exp (t 1) • x.2.1,exp (-(t 1)) • x.2.2)) := by
  rw [a,act_block]
  exact Prod.ext (QMat.act_a _ _ _) (QMat.act_a _ _ _)

theorem a_zero : a 0 = 1 := by
  unfold a
  rw [Pi.zero_apply,Pi.zero_apply,QMat.sp.a_zero]
  exact block_one

theorem a_cont : Continuous a := by
  have hc : Continuous QMat.sp.a := continuous_subtypeVal.comp
    (QMat.sp.cont.comp (continuous_id'.prodMk continuous_const))
  exact block_cont.comp ((hc.comp (continuous_apply 0)).prodMk
    (hc.comp (continuous_apply 1)))

end BMSZ.Analysis.Principal.Model.SpFour
