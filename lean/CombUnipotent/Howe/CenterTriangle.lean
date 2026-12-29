import CombUnipotent.Howe.CenterExchange

/-!
# The middle exchange preserves both matrix triangles

The middle exchange can reverse the order of just one pair of
indices. The antidiagonal entries at this pair are zero for every
skew matrix, also when the dimension is two.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module BMSZ.AC BMSZ.Howe.JointTest
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  {m : ℕ} (o : Orthogonal Q m) (i : Fin m)

theorem reflected_entry (hε : Q.ε = 1) (X : matrixLie Q) (a b : Fin m) :
    o.entry X.val a b = -o.entry X.val b.rev a.rev := by
  rw [← o.read_row,← o.read_row,Adaptation.w,Adaptation.w,Fin.rev_rev]
  have h := X.prop (o.v b) (o.v a.rev)
  rw [Q.B_swap (o.v a.rev) (X.val (o.v b)),hε,one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem cross_zero (hε : Q.ε = 1) (X : matrixLie Q) (a : Fin m) :
    o.entry X.val a a.rev = 0 := by
  have h := reflected_entry o hε X a a.rev
  rw [Fin.rev_rev] at h
  exact neg_eq_self.mp h.symm

theorem switch_order (hm : Even m) (hi : i.val + 1 = m/2)
    (a b : Fin m) (h : a ≤ b) : switch i a ≤ switch i b ∨ b = a.rev := by
  obtain ⟨k,hk⟩ := hm
  simp only [switch,Equiv.swap_apply_def,Fin.le_def,Fin.ext_iff,Fin.val_rev]
  split_ifs <;> (try simp only [Fin.val_rev]) <;> omega

theorem switch_upper (hm : Even m) (hi : i.val + 1 = m/2)
    (hε : Q.ε = 1) (X : matrixLie Q) (h : Upper (o.entry X.val)) :
    Upper (o.entry (Isometry.adjoint (swapLines o i) X).val) := by
  intro a b he
  rw [interchange_entry]
  rcases switch_order i hm hi b a he with e|rfl
  · exact h _ _ e
  rw [switch_rev]
  simpa only [Fin.rev_rev] using cross_zero o hε X (switch i b).rev

theorem switch_lower (hm : Even m) (hi : i.val + 1 = m/2)
    (hε : Q.ε = 1) (X : matrixLie Q) (h : Lower (o.entry X.val)) :
    Lower (o.entry (Isometry.adjoint (swapLines o i) X).val) := by
  intro a b he
  rw [interchange_entry]
  rcases switch_order i hm hi a b he with e|rfl
  · exact h _ _ e
  rw [switch_rev,cross_zero o hε]

theorem switch_diagonal (X : matrixLie Q) (h : Toral (o.entry X.val)) :
    Toral (o.entry (Isometry.adjoint (swapLines o i) X).val) := by
  intro a b he
  rw [interchange_entry]
  exact h _ _ ((switch i).injective.ne he)

end BMSZ.Howe.CenterIndex
