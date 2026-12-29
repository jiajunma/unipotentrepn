import CombUnipotent.Howe.JointAction
import CombUnipotent.Classical.Weights

/-!
# The two half-trace corrections

The skew matrix on the complete orthogonal space has trace zero.
Only half of the symplectic space occurs in the polynomial labels.
Each of its active diagonal entries occurs once for every row.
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

theorem row_sum [FiniteDimensional ℂ V] (X : End ℂ V) : ∑ i, o.entry X i i = LinearMap.trace ℂ V X := by
  have he : ∑ i, (P.B (o.w i)).smulRight (X (o.v i)) = X := by
    ext x
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.smulRight_apply, o.read x _ _ 1 (o.dual _),mul_one,← map_smul]
    rw [← map_sum,o.expand]
  conv_rhs => rw [← he,map_sum]
  simp only [LinearMap.trace_smulRight,o.read_row]

theorem row_trace [FiniteDimensional ℂ V] {Y : End ℂ E} {X : End ℂ V}
    (h : t.RowAction Y X) (hx : X ∈ P.g) :
    diagonalSum (linearPart (t.phase o s hn) Y) = 0 := by
  rw [diagonalSum,Fintype.sum_prod_type_right]
  simp [t.row_linear o s hn h,row_sum,P.trace_g hx]

theorem col_trace {Y : End ℂ E} {Z : End ℂ W} (h : t.ColAction Y Z) :
    diagonalSum (linearPart (t.phase o s hn) Y) =
      m * ∑ i, s.entry Z (last i) (last i) := by
  rw [diagonalSum,Fintype.sum_prod_type]
  simp [t.col_linear o s hn h]

end TensorChart

end BMSZ.Howe.JointTest
