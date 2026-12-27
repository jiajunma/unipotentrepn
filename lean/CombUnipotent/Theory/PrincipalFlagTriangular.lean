import CombUnipotent.Theory.PrincipalFlagColumns

/-! # The refined parabolic is triangular on the full defining space -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

namespace Adapted
variable (A : Adapted F r) (g : minimal D F e)

theorem triangular (hr : r ≤ 1) : (A.matrix g).IsUpperTriangular := by
  intro i j h
  rcases i with i|i|i <;> rcases j with j|j|j
  · exact (A.left_block g i j).trans
      ((congrArg Complex.ofReal (entry_upper g (left_lt.mp h))).trans Complex.ofReal_zero)
  · exact ((left_middle i j).asymm h).elim
  · exact ((left_right (r:=r) i j).asymm h).elim
  · exact A.middle_left g i j
  · have hi : i = j := Fin.ext (by omega)
    subst j
    exact (lt_irrefl _ h).elim
  · exact ((middle_right i j).asymm h).elim
  · exact A.right_left g i j
  · exact A.right_middle g i j
  exact (A.right_block g i j).trans
    ((congrArg Complex.ofReal (entry_upper g⁻¹ (right_lt.mp h))).trans Complex.ofReal_zero)

theorem paired (i : Slots b) :
    A.matrix g (left i) (left i) * A.matrix g (right i) (right i) = 1 := by
  rw [A.left_block,A.right_block,diagonal_slot,diagonal_slot,map_inv]
  simp

theorem det (hr : r ≤ 1) :
    LinearMap.det (D.act g.val).val.toLinearMap =
      ∏ j : Fin r, A.matrix g (middle j) (middle j) := by
  have hm : (A.matrix g).det = LinearMap.det (D.act g.val).val.toLinearMap :=
    LinearMap.det_toMatrix (A.basis e) _
  rw [← hm,Matrix.det_of_isUpperTriangular (A.triangular g hr),product,mul_left_comm,
    ← Finset.prod_mul_distrib]
  simp [A.paired]

theorem middle_one (hr : r ≤ 1) (hd : LinearMap.det (D.act g.val).val.toLinearMap = 1)
    (j : Fin r) : A.matrix g (middle j) (middle j) = 1 := by
  rw [A.det g hr] at hd
  have he : r = 1 := Nat.le_antisymm hr (Nat.zero_lt_of_lt j.isLt)
  subst r
  rw [show j = 0 from Subsingleton.elim _ _]
  simpa using hd

theorem all_one (hr : r ≤ 1) (hd : LinearMap.det (D.act g.val).val.toLinearMap = 1)
    (hg : diagonal D F e g = 1) (i : Index b r) : A.matrix g i i = 1 := by
  rcases i with i|i|i
  · exact (A.left_block g i i).trans (by rw [diagonal_slot,hg]; rfl)
  · exact A.middle_one g hr hd i
  exact (A.right_block g i i).trans (by rw [diagonal_slot,map_inv,hg,inv_one]; rfl)

end Adapted

end BMSZ.Theory.PrincipalFlag
