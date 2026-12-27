import CombUnipotent.Analysis.SpFourTopology
import CombUnipotent.Analysis.PrincipalWittWall
import CombUnipotent.Analysis.HeisenbergOrthogonal

/-! # Adjoint rows of a three-by-four quaternionic matrix -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

abbrev M := V × V
abbrev Row := SpFour.Space
abbrev Rows := Row × Row × Row

def entry : Quat ≃L[ℝ] QMat.H := QMat.pack.symm.trans QuaternionAxes.bar

theorem entry_dot (a b : Quat) : ⟪entry a,entry b⟫_ℝ = (mul (adj a) b).1.re := by
  simp only [entry,ContinuousLinearEquiv.trans_apply,QuaternionAxes.bar_inner]
  rw [QMat.dot_one,QMat.pack.apply_symm_apply,QMat.pack.apply_symm_apply]

def row (p : Space → Quat) (x : M) : Row :=
  ((entry (p x.1.1),entry (p x.2.1)),(entry (p x.1.2),entry (p x.2.2)))

def rows (x : M) : Rows :=
  (row Prod.fst x,row (fun y ↦ y.2.1) x,row (fun y ↦ y.2.2) x)

def column (p : Row → QMat.H) (u : Rows) : Space :=
  (entry.symm (p u.1),entry.symm (p u.2.1),entry.symm (p u.2.2))

def array : M ≃L[ℝ] Rows := LinearEquiv.toContinuousLinearEquiv {
  toFun := rows
  invFun := fun u ↦ ((column (fun y ↦ y.1.1) u,column (fun y ↦ y.2.1) u),
    (column (fun y ↦ y.1.2) u,column (fun y ↦ y.2.2) u))
  left_inv := by intro x; simp [column,rows,row]
  right_inv := by intro x; simp [column,rows,row]
  map_add' := by intros; simp [rows,row]
  map_smul' := by intros; simp [rows,row] }

def metric (x y : M) : ℝ :=
  (datum.dot x.1.1 y.1.1 + datum.dot x.1.2 y.1.2) +
  (datum.dot x.2.1 y.2.1 + datum.dot x.2.2 y.2.2)

def trace (x y : Rows) := SpFour.dot x.1 y.1 +
  SpFour.dot x.2.1 y.2.1 + SpFour.dot x.2.2 y.2.2

theorem trace_metric (x y : M) : trace (array x) (array y) = metric x y := by
  have hd (p q) : datum.dot p q = (Three.h p q).1.re := rfl
  change trace (rows x) (rows y) = _
  simp only [trace,rows,row,SpFour.dot,QFour.dot,QMat.dot,entry_dot,metric,hd,Three.h,
    Prod.fst_add,Complex.add_re]
  abel

def swap (x : M) : M := (x.2,x.1)
def exchange (r : Rows) : Rows := (SpFour.J r.1,SpFour.J r.2.1,SpFour.J r.2.2)

theorem array_swap (x : M) : array (swap x) = exchange (array x) := rfl

def rowOp (g : SpFour.G) : Rows ≃L[ℝ] Rows :=
  (SpFour.act g).prodCongr ((SpFour.act g).prodCongr (SpFour.act g))

def move (g : SpFour.G) : M ≃L[ℝ] M := (array.trans (rowOp g)).trans array.symm

theorem rows_move (g : SpFour.G) (x : M) : array (move g x) = rowOp g (array x) :=
  array.apply_symm_apply _

theorem move_mul (g h : SpFour.G) (x : M) :
    move (g*h) x = move g (move h x) := by
  apply array.injective
  rw [rows_move,rows_move,rows_move]
  rfl

theorem move_one (x : M) : move 1 x = x := by
  apply array.injective
  rw [rows_move]
  rfl

theorem move_cont (x : M) : Continuous (fun g ↦ move g x) := by
  have h (r : Row) : Continuous fun g ↦ SpFour.act g r :=
    SpFour.act_cont.comp (continuous_id'.prodMk continuous_const)
  exact array.symm.continuous.comp
    ((h (array x).1).prodMk ((h (array x).2.1).prodMk (h (array x).2.2)))

theorem move_preserves (g : SpFour.G) (x y : M) :
    metric (move g x) (swap (move g y)) = metric x (swap y) := by
  rw [← trace_metric,← trace_metric,array_swap,array_swap,rows_move,rows_move]
  simp only [trace,exchange,rowOp,ContinuousLinearEquiv.prodCongr_apply,SpFour.preserves]

theorem move_compact (k : SpFour.K) (x y : M) :
    metric (move k.val x) (move k.val y) = metric x y := by
  rw [← trace_metric,← trace_metric,rows_move,rows_move]
  simp only [trace,rowOp,ContinuousLinearEquiv.prodCongr_apply,SpFour.dot_compact]

end BMSZ.Analysis.Principal.Model.Rectangular
