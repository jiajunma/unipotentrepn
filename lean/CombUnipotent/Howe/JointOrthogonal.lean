import CombUnipotent.Howe.JointTraces
import CombUnipotent.Howe.JointOpposite

/-!
# Action on the orthogonal variable

The diagonal correction vanishes on the whole orthogonal Lie algebra.
Both the positive and the negative test follow in the given adapted basis.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {H : ClassicalSpace E}
open BMSZ.Theory.Paper.JAMS
variable {m n : ℕ}
open Adaptation
namespace TensorChart

variable (t : TensorChart P Q H) (o : Orthogonal P m) (s : Symplectic Q n) (hn : Even n)
variable {l : ℕ} (r : l ≤ m / 2) (c : l ≤ n / 2) {Y : End ℂ E} {X : End ℂ V} {Z : End ℂ W}

def labels :=
  square (r.trans (Nat.div_le_self m 2)) c

theorem labels_injective : Function.Injective (Function.uncurry (labels r c)) :=
  square_injective _ _

theorem row_block (h : t.RowAction Y X) :
    linearPart (t.phase o s hn) Y = rows (o.entry X) :=
  funext fun i ↦ funext fun j ↦ t.row_linear o s hn h i j

theorem row_torus (h : t.RowAction Y X) (hx : Toral (o.entry X)) :
    DiagonalBlock (t.phase o s hn) (labels r c) Y
      (fun i ↦ o.entry X (first (Fin.castLE r i)) (first (Fin.castLE r i))) 0 := by
  refine ⟨t.row_lower o s hn h,t.row_raise o s hn h,?_⟩
  rw [t.row_block o s hn h]
  exact hx.rows_scale (r.trans (Nat.div_le_self m 2)) c

variable [FiniteDimensional ℂ V]

theorem row_positive (h : t.RowAction Y X) (hx : X ∈ P.g) (hu : Upper (o.entry X)) :
    PositiveBlock (t.phase o s hn) (labels r c) Y := by
  refine ⟨t.row_raise o s hn h,t.row_trace o s hn h hx,?_,?_⟩
  · rw [t.row_block o s hn h]
    exact hu.rows_strict _ _
  rw [t.row_lower o s hn h]
  intros
  rfl

theorem row_negative (h : t.RowAction Y X) (hx : X ∈ P.g) (hd : Lower (o.entry X)) :
    NegativeBlock (t.phase o s hn) (labels r c) Y := by
  refine ⟨t.row_lower o s hn h,t.row_trace o s hn h hx,?_,?_⟩
  · rw [t.row_block o s hn h,opposite_rows]
    exact hd.opposite_upper.rows_strict _ _
  rw [t.row_raise o s hn h]
  intros
  rfl

end TensorChart

end BMSZ.Howe.JointTest
