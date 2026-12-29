import CombUnipotent.Howe.JointIsotropic

/-!
# Action on the symplectic variable

The diagonal piece uses the second half of the symplectic
coordinates in their original order. Both triangular tests refer
to the entire defining matrix.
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

theorem col_positive (h : t.ColAction Y Z) (hu : Upper (s.entry Z)) :
    PositiveBlock (t.phase o s hn) (labels r c) Y := by
  refine ⟨t.no_creation o s hn h (fun _ _ e ↦ hu _ _ e.le),?_,?_,
    t.active_contraction o s hn r c h⟩
  · rw [t.col_trace o s hn h]
    simp [hu _ _ le_rfl]
  rw [t.col_block o s hn h]
  apply Upper.cols_strict
  intro i j e
  apply hu
  exact Nat.add_le_add_left e _

theorem col_negative (h : t.ColAction Y Z) (hd : Lower (s.entry Z)) :
    NegativeBlock (t.phase o s hn) (labels r c) Y := by
  refine ⟨t.no_contraction o s hn h (fun _ _ e ↦ hd _ _ e.le),?_,?_,
    t.active_creation o s hn r c h⟩
  · rw [t.col_trace o s hn h]
    simp [hd _ _ le_rfl]
  rw [t.col_block o s hn h,opposite_cols]
  apply Upper.cols_strict
  apply Lower.opposite_upper
  intro i j e
  apply hd
  exact Nat.add_le_add_left e _

theorem col_torus (h : t.ColAction Y Z) (hd : Toral (s.entry Z)) :
    DiagonalBlock (t.phase o s hn) (labels r c) Y 0
      (fun i ↦ s.entry Z (last (Fin.castLE c i)) (last (Fin.castLE c i))) := by
  refine ⟨t.no_contraction o s hn h (fun _ _ e ↦ hd _ _ e.ne),
    t.no_creation o s hn h (fun _ _ e ↦ hd _ _ e.ne'),?_⟩
  rw [t.col_block o s hn h]
  apply Toral.cols_scale
  intro i j e
  exact hd _ _ (last_injective.ne e)

end TensorChart

end BMSZ.Howe.JointTest
