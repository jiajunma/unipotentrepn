import CombUnipotent.Symmetric.MarkedPermWeight
import CombUnipotent.Symmetric.MarkedCartanFlag
import CombUnipotent.Annihilator.Coherent

/-! # The full reflection group in the actual type A weight space -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Equiv BMSZ.Counting.Continuation.AV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n)

theorem positive_indices (α : (roots B a).positive) :
    ∃ i j, a i < a j ∧ root B i j = α.val :=
  (positive_iff B a _).mp ((positives_complete B a _).mp α.property)

theorem reflect_eq (α : (roots B a).positive) {i j : Fin n} (h : root B i j = α.val) :
    (roots B a).reflect α = permWeight B a (swap (a i) (a j)) := by
  apply LinearEquiv.ext
  intro ν
  rw [Flag.Roots.reflect_apply]
  rw [← h, roots_coroot]
  exact (permWeight_swap B a i j ν).symm

/-- Positive representative of the reflection interchanging two ordered positions. -/
def positiveAt (k l : Fin n) (h : k < l) : (roots B a).positive :=
  ⟨root B (a.symm k) (a.symm l), (roots_mem B a _ _).mpr (by simpa using h)⟩

theorem reflect_at (k l : Fin n) (h : k < l) :
    (roots B a).reflect (positiveAt B a k l h) = permWeight B a (swap k l) := by
  rw [reflect_eq B a _ (i := a.symm k) (j := a.symm l) rfl, a.apply_symm_apply,
    a.apply_symm_apply]

theorem swap_mem_weyl (k l : Fin n) (h : k ≠ l) :
    permWeight B a (swap k l) ∈ (roots B a).weyl := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [← reflect_at B a k l h]
    exact ((roots B a).reflection _).property
  · rw [swap_comm, ← reflect_at B a l k h]
    exact ((roots B a).reflection _).property

theorem permWeight_mem (g : S n) : permWeight B a g ∈ (roots B a).weyl := by
  refine g.swap_induction_on ?_ ?_
  · rw [map_one]
    exact (roots B a).weyl.one_mem
  · intro τ k l h ih
    rw [map_mul]
    exact (roots B a).weyl.mul_mem (swap_mem_weyl B a k l h) ih

theorem weyl_eq_range : (roots B a).weyl = (permWeight B a).range := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨α, rfl⟩
    obtain ⟨i, j, _, h⟩ := positive_indices B a α
    exact ⟨_, (reflect_eq B a α h).symm⟩
  · rintro _ ⟨g, rfl⟩
    exact permWeight_mem B a g

def weylEquiv : S n ≃* (roots B a).weyl :=
  (MonoidHom.ofInjective (permWeight_injective B a)).trans
    (MulEquiv.subgroupCongr (weyl_eq_range B a).symm)

theorem weylEquiv_val (g : S n) : (weylEquiv B a g).val = permWeight B a g := rfl

theorem weylEquiv_apply (g : S n) (w : Fin n → ℂ) :
    (weylEquiv B a g).val (numberedWeight B a w) = numberedWeight B a (w ∘ g.symm) :=
  permWeight_apply B a g w

theorem weylEquiv_swap (k l : Fin n) (h : k < l) :
    weylEquiv B a (swap k l) = (roots B a).reflection (positiveAt B a k l h) :=
  Subtype.ext (reflect_at B a k l h).symm

end BMSZ.Counting.Symmetric.Marked.Cartan
