import CombUnipotent.Howe.JointOrthogonal

/-!
# Isotropy and the two off-diagonal symplectic blocks

The upper action has no pair creation. Its contraction vanishes
on the chosen rectangle by orthogonal isotropy. The opposite
action uses the isotropic dual labels.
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

theorem col_block (h : t.ColAction Y Z) :
    linearPart (t.phase o s hn) Y =
      cols (fun i j ↦ s.entry Z (last i) (last j)) :=
  funext fun i ↦ funext fun j ↦ t.col_linear o s hn h i j

theorem no_creation (h : t.ColAction Y Z)
    (hu : ∀ i j, j < i → s.entry Z i j = 0) : raisePart (t.phase o s hn) Y = 0 := by
  funext i j
  have he : (last j.2).rev < last i.2 := by
    obtain ⟨k,hk⟩ := hn
    simp only [Fin.lt_def,Fin.val_rev,last]
    omega
  rw [t.col_raise o s hn h,hu _ _ he,mul_zero,mul_zero]
  rfl

theorem no_contraction (h : t.ColAction Y Z)
    (hd : ∀ i j, i < j → s.entry Z i j = 0) : lowerPart (t.phase o s hn) Y = 0 := by
  funext i j
  have he : (last i.2).rev < last j.2 := by
    obtain ⟨k,hk⟩ := hn
    simp only [Fin.lt_def,Fin.val_rev,last]
    omega
  rw [t.col_lower o s hn h,hd _ _ he,neg_zero,mul_zero,mul_zero]
  rfl

theorem active_contraction (h : t.ColAction Y Z) (i j a b : Fin l) :
    lowerPart (t.phase o s hn) Y (labels r c i j) (labels r c a b) = 0 := by
  rw [t.col_lower o s hn h]
  erw [o.iso_v (Fin.castLE r i) (Fin.castLE r a),mul_zero,zero_mul,mul_zero]

theorem active_creation (h : t.ColAction Y Z) (i j a b : Fin l) :
    raisePart (t.phase o s hn) Y (labels r c i j) (labels r c a b) = 0 := by
  rw [t.col_raise o s hn h]
  erw [o.iso_w (Fin.castLE r i) (Fin.castLE r a),zero_mul,mul_zero]

end TensorChart

end BMSZ.Howe.JointTest
