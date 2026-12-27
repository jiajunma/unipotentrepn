import CombUnipotent.Analysis.QuaternionRectangular

/-! # Commutation of the two quaternionic matrix actions -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

def onCols (F : Space → Space) (x : M) : M :=
  ((F x.1.1,F x.1.2),(F x.2.1,F x.2.2))

def combination (p q r : Quat) (x : Space) :=
  mul p x.1 + mul q x.2.1 + mul r x.2.2

def along (p q r : Quat) (x : Rows) : Row :=
  SpFour.right (adj p) x.1 + SpFour.right (adj q) x.2.1 + SpFour.right (adj r) x.2.2

theorem entry_mul (p q : Quat) :
    entry (mul p q) = QMat.pack.symm (mul (QMat.pack (entry q)) (adj p)) := by
  apply QMat.pack.injective
  simp only [entry,ContinuousLinearEquiv.trans_apply,QMat.pack_bar,
    ContinuousLinearEquiv.apply_symm_apply,adj_mul]

theorem row_along (p q r : Quat) (x : M) :
    row (combination p q r) x = along p q r (array x) := by
  change row _ _ = along _ _ _ (rows x)
  simp only [row,combination,map_add,entry_mul,along,rows,SpFour.right,QFour.right,QFour.right₂,
    Prod.mk_add_mk]

theorem row_commute (p q r : Quat) (g : SpFour.G) (x : M) :
    row (combination p q r) (move g x) = SpFour.act g (row (combination p q r) x) := by
  rw [row_along,row_along,rows_move]
  simp only [along,map_add,SpFour.act_right]
  rfl

def Quaternionic (F : Space →ₗ[ℝ] Space) : Prop :=
  ∀ q x, F (Three.right q x) = Three.right q (F x)

theorem expand (F : Space →ₗ[ℝ] Space) (h : Quaternionic F) (x : Space) :
    F x = Three.right x.1 (F (first e)) +
      Three.right x.2.1 (F second) + Three.right x.2.2 (F last) := by
  rw [← h,← h,← h,← map_add,← map_add]
  simp [Three.right,first,second,last,QMat.e_mul,QMat.zero_mul]

theorem row_nat (f : Space → Quat) (F : Space →ₗ[ℝ] Space)
    (g : SpFour.G) (x : M) (hf : ∀ x, f (F x) = combination (f (F (first e))) (f (F second))
      (f (F last)) x) :
    row f (onCols F (move g x)) = SpFour.act g (row f (onCols F x)) := by
  have he (y : M) : row f (onCols F y) =
      row (combination (f (F (first e))) (f (F second)) (f (F last))) y := by
    change row (f ∘ F) y = _
    rw [show f ∘ F = _ from funext hf]
  rw [he,he,row_commute]

theorem commute (F : Space →ₗ[ℝ] Space) (h : Quaternionic F) (g : SpFour.G) (x : M) :
    onCols F (move g x) = move g (onCols F x) := by
  apply array.injective
  rw [rows_move]
  change rows _ = rowOp g (rows _)
  refine Prod.ext (row_nat Prod.fst F g x ?_) (Prod.ext
    (row_nat (fun y ↦ y.2.1) F g x ?_) (row_nat (fun y ↦ y.2.2) F g x ?_))
  all_goals
    intro y
    rw [expand F h y]
    rfl

theorem commute_source (k : Three.G) (g : SpFour.G) (x : M) :
    onCols k (move g x) = move g (onCols k x) :=
  commute k.val.1.toLinearMap (datum.comm k) g x

theorem commute_complex (g : SpFour.G) (x : M) :
    onCols datum.J (move g x) = move g (onCols datum.J x) :=
  commute _ Three.hermitian.R_J g x

end BMSZ.Analysis.Principal.Model.Rectangular
