import CombUnipotent.Howe.JointEntries

/-!
# The three blocks of the row and column actions

On the orthogonal side both off-diagonal blocks vanish.
For the symplectic action each off-diagonal block factors through
one of the two isotropic pairings on the row labels.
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

variable {Y : End ℂ E} {X : End ℂ V} {Z : End ℂ W}

theorem row_linear (h : t.RowAction Y X) (i j : Fin m × Fin (n/2)) :
    linearPart (t.phase o s hn) Y i j =
      o.entry X i.1 j.1 * if i.2 = j.2 then 1 else 0 := by
  change up (t.phase o s hn) i (Y (t.tensor _ _)) = _
  rw [h,t.read_up,o.read_row,s.qp hn]

theorem row_lower (h : t.RowAction Y X) :
    lowerPart (t.phase o s hn) Y = 0 := by
  funext i j
  change down (t.phase o s hn) i (Y (t.tensor _ _)) = 0
  rw [h,t.read_down,s.pp hn,mul_zero,mul_zero]

theorem row_raise (h : t.RowAction Y X) :
    raisePart (t.phase o s hn) Y = 0 := by
  funext i j
  change up (t.phase o s hn) i (Y (t.normalizer • t.tensor _ _)) = 0
  rw [map_smul,h,map_smul,t.read_up,s.qq hn,mul_zero,smul_zero]

theorem col_linear (h : t.ColAction Y Z) (i j : Fin m × Fin (n/2)) :
    linearPart (t.phase o s hn) Y i j =
      (if i.1 = j.1 then 1 else 0) * s.entry Z (last i.2) (last j.2) := by
  change up (t.phase o s hn) i (Y (t.tensor _ _)) = _
  rw [h,t.read_up,o.dual,Adaptation.p,s.read_q hn]

theorem col_lower (h : t.ColAction Y Z) (i j : Fin m × Fin (n/2)) :
    lowerPart (t.phase o s hn) Y i j =
      -2 * I * (t.scale * P.B (o.v i.1) (o.v j.1) * -s.entry Z (last i.2).rev (last j.2)) := by
  change down (t.phase o s hn) i (Y (t.tensor _ _)) = _
  rw [h,t.read_down]
  erw [s.read_p hn Z i.2 (last j.2)]

theorem col_raise (h : t.ColAction Y Z) (i j : Fin m × Fin (n/2)) :
    raisePart (t.phase o s hn) Y i j =
      t.normalizer * (P.B (o.w i.1) (o.w j.1) * s.entry Z (last i.2) (last j.2).rev) := by
  change up (t.phase o s hn) i (Y (t.normalizer • t.tensor _ _)) = _
  rw [map_smul,h,map_smul,smul_eq_mul,t.read_up]
  erw [s.read_q hn Z i.2 (last j.2).rev]

end TensorChart

end BMSZ.Howe.JointTest
