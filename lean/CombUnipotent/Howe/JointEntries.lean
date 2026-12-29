import CombUnipotent.Howe.JointPhase

/-!
# Reading the entries of the defining matrices

The coordinates are the actual entries in an adapted basis.
The two half-rows of the alternating form have opposite signs.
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

namespace Adaptation
variable {f : Family} (b : Adaptation P m f)

def entry (X : End ℂ V) (i j : Fin m) := b.b.symm (X (b.v j)) i

theorem expand (x : V) : ∑ i, (b.b.symm x) i • b.v i = x := by
  have he : ∑ i, (b.b.symm x) i • Pi.single i (1:ℂ) = b.b.symm x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,LinearEquiv.apply_symm_apply,v] using congrArg b.b he

theorem read (x z : V) (i : Fin m) (c : ℂ)
    (h : ∀ j, P.B z (b.v j) = if i = j then c else 0) :
    P.B z x = b.b.symm x i * c := by
  conv_lhs => rw [← b.expand x]
  simp [map_sum,h]

theorem read_row (o : Orthogonal P m) (X : End ℂ V) (i j : Fin m) :
    P.B (o.w i) (X (o.v j)) = o.entry X i j := by
  rw [o.read _ _ i 1 (o.dual i),mul_one,entry]

variable (s : Symplectic Q n) (hn : Even n) (Y : End ℂ W)
include hn

theorem read_q (i : Fin (n/2)) (j : Fin n) :
    Q.B (s.q i) (Y (s.v j)) = s.entry Y (last i) j := by
  rw [s.read _ _ (last i) 1,mul_one,entry]
  intro k
  obtain ⟨l,hl⟩ := hn
  simp only [q,w,form,Family.gram,Matrix.of_apply,Fin.ext_iff,Fin.val_rev,last]
  split_ifs <;> first | rfl | omega

theorem read_p (i : Fin (n/2)) (j : Fin n) :
    Q.B (s.p i) (Y (s.v j)) = -s.entry Y (last i).rev j := by
  rw [s.read _ _ (last i).rev (-1),mul_neg_one,entry]
  intro k
  obtain ⟨l,hl⟩ := hn
  simp only [p,form,Family.gram,Matrix.of_apply,Fin.ext_iff,Fin.val_rev,last]
  split_ifs <;> first | rfl | omega

end Adaptation

end BMSZ.Howe.JointTest
