import CombUnipotent.AC.HomPreserve

/-! # Changing a single matrix index on the rectangle -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical

variable {κ ι η : Type} [Fintype κ] [Fintype ι] [Fintype η]
  [DecidableEq κ] [DecidableEq ι] [DecidableEq η]
  (e : κ × ι ≃ η)

/-- With the first index fixed, apply the matrix to the second. -/
def along (A : Matrix ι ι ℂ) : Matrix η η ℂ :=
  Matrix.of fun i j ↦ if (e.symm i).1 = (e.symm j).1 then
    A (e.symm i).2 (e.symm j).2 else 0

omit [Fintype κ] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem along_entry (A : Matrix ι ι ℂ) (a b : κ) (i j : ι) :
    along e A (e (a,i)) (e (b,j)) = if a = b then A i j else 0 := by
  simp only [along,Matrix.of_apply,Equiv.symm_apply_apply]

omit [Fintype κ] [Fintype ι] [Fintype η] in
theorem along_id : along e 1 = 1 := by
  ext u v
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective v
  simp only [along_entry,Matrix.one_apply,e.injective.eq_iff,Prod.mk.injEq]
  by_cases h : a = b <;> simp [h]

omit [DecidableEq ι] [DecidableEq η] in
theorem along_mul (A B : Matrix ι ι ℂ) :
    along e (A * B) = along e A * along e B := by
  ext u v
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective v
  rw [along_entry,Matrix.mul_apply,Matrix.mul_apply]
  conv => rhs; rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,along_entry,ite_mul,zero_mul,Finset.sum_ite_irrel]
  simp [mul_ite,Finset.sum_ite_irrel]

omit [Fintype κ] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem along_transpose (A : Matrix ι ι ℂ) :
    (along e A)ᵀ = along e Aᵀ := by
  ext i j
  simp only [along,Matrix.transpose_apply,Matrix.of_apply,eq_comm]

omit [DecidableEq ι] [DecidableEq η] in
theorem along_apply {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Matrix ι ι ℂ) (a : κ) (i : ι) (f : η → V) :
    (∑ u, along e A u (e (a,i)) • f u) = ∑ j, A j i • f (e (a,j)) := by
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_prod_type,along_entry,ite_smul,Finset.sum_ite_irrel]

def Compatible (σ : η → Bool) (s : ι → Bool) : Prop :=
  ∀ a i j, s i = s j → σ (e (a,i)) = σ (e (a,j))

omit [Fintype κ] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem along_blocks {s : ι → Bool} {σ : η → Bool} (h : Compatible e σ s)
    {A : Matrix ι ι ℂ} (ha : Respects s A) : Respects σ (along e A) := by
  intro u v hn
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective v
  rw [along_entry]
  split
  · subst b
    exact ha i j fun hij ↦ hn (h a i j hij)
  exact rfl

end BMSZ.AC.TypeA.HomCompact
