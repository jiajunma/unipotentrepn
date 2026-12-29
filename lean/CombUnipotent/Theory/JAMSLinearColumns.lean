import CombUnipotent.Theory.JAMSLinearCoordinates

/-! # Matrix entries, upper triangularity and the Cartan projection in type A -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem end_matrix {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) (x :
    Family.linear.Lie n) :
    LinearMap.toMatrix B B (asEnd B x) = x.val := by
  exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv B x.val

theorem end_entry {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) (x :
    Family.linear.Lie n) (i j : Fin n) :
    entry B (asEnd B x) i j = x.val i j := by
  rw [entry_matrix]
  have h : LinearMap.toMatrix B B (asEnd B x) = x.val :=
    LinearMap.toMatrixAlgEquiv_toLinAlgEquiv B x.val
  rw [h]

theorem end_column {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) (x :
    Family.linear.Lie n) (j : Fin n) :
    asEnd B x (B j) = ∑ i, x.val i j • B i := by exact Matrix.toLinAlgEquiv_self B x.val j

theorem end_injective {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) :
    Function.Injective (asEnd B) := by
  intro x y hxy
  apply Subtype.ext
  apply (Matrix.toLinAlgEquiv B).injective
  exact hxy

theorem end_triangular {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) (x
    : Family.linear.Lie n) :
    asEnd B x ∈ triangular B (Equiv.refl _) ↔ ∀ i j, j < i → x.val i j = 0 := by
  rw [mem_triangular]
  have h : LinearMap.toMatrix B B (asEnd B x) = x.val :=
    LinearMap.toMatrixAlgEquiv_toLinAlgEquiv B x.val
  simp only [entry_matrix, h, Equiv.refl_apply]

theorem end_diagonal {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) (x :
    Family.linear.Lie n) (h : asEnd B x ∈ triangular B (Equiv.refl _)) (i : Fin n) :
    (projection B (Equiv.refl _) ⟨asEnd B x, h⟩).val (B i) = x.val i i • B i := by
  rw [projection_apply, entry_matrix]
  have hM : LinearMap.toMatrix B B (asEnd B x) = x.val := by
    exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv B x.val
  rw [hM]

theorem end_projected_entry {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ
    V) (a : Equiv.Perm (Fin n)) (x : triangular B a) (i : Fin n) :
    entry B (projection B a x).val i i = entry B x.val i i := by
  exact read_eigenvalue B (projection_apply B a x i)

end BMSZ.Theory.Paper.JAMS.Family
