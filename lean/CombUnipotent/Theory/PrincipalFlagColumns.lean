import CombUnipotent.Theory.PrincipalFlagBasis

/-! # The two outer diagonal blocks are paired inverses -/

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

def matrix : Matrix (Index b r) (Index b r) ℂ :=
  LinearMap.toMatrix (A.basis e) (A.basis e) (D.act g.val).val.toLinearMap

theorem matrix_apply (i j : Index b r) :
    A.matrix g i j = A.write e ((D.act g.val).val (A.basis e j)) i := by
  rw [matrix,LinearMap.toMatrix_apply,A.basis_apply]
  rfl

theorem matrix_left (i : Index b r) (j : Slots b) :
    A.matrix g i (left j) = pack e r ((fun k ↦ (entry g (e k) j : ℂ),0),0) i := by
  rw [A.matrix_apply,A.basis_left,column,A.read_inl]

theorem left_block (i j : Slots b) : A.matrix g (left i) (left j) = (entry g i j : ℂ) := by
  rw [A.matrix_left]
  change (entry g (e (e.symm i)) j : ℂ) = _
  rw [Equiv.apply_symm_apply]

theorem middle_left (i : Fin r) (j : Slots b) : A.matrix g (middle i) (left j) = 0 :=
  A.matrix_left g _ _

theorem right_left (i j : Slots b) : A.matrix g (right i) (left j) = 0 :=
  A.matrix_left g _ _

theorem matrix_right (i : Slots b) (j : Index b r) :
    A.c * A.matrix g (right i) j =
      C.B (F.inl (fun k ↦ (entry g⁻¹ (e k) i : ℂ))) (A.basis e j) := by
  have he := (D.act g.val).property.1 (F.inl (fun k ↦ (entry g⁻¹ (e k) i : ℂ))) (A.basis e j)
  rw [← he,← column]
  have hi : D.act (g⁻¹).val = (D.act g.val)⁻¹ := map_inv D.act g.val
  rw [hi]
  have hx (x : V) : (D.act g.val).val (((D.act g.val)⁻¹).val x) = x :=
    (D.act g.val).val.apply_symm_apply x
  rw [hx,A.pair_apply e,A.matrix_apply]
  simp

theorem right_middle (i : Slots b) (j : Fin r) : A.matrix g (right i) (middle j) = 0 := by
  apply mul_left_cancel₀ A.nonzero
  rw [A.matrix_right,A.pair_apply e]
  simp only [A.write_basis]
  simp [middle,right,Index]

theorem right_block (i j : Slots b) : A.matrix g (right i) (right j) =
    (entry g⁻¹ j i : ℂ) := by
  apply mul_left_cancel₀ A.nonzero
  rw [A.matrix_right,A.pair_apply e]
  obtain ⟨k,rfl⟩ := e.surjective j
  simp only [A.write_basis]
  simp [right,Index,dotProduct]

end Adapted

end BMSZ.Theory.PrincipalFlag
