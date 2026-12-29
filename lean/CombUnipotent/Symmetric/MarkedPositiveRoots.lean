import CombUnipotent.Symmetric.MarkedRootVector

/-! # Positive roots for an ordered diagonal and the normalized coroots -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : Equiv.Perm (Fin n))

def Positive (α : Dual K (diagonalLie B)) : Prop :=
  α ≠ 0 ∧ ∃ f ∈ triangular B a, RootVector B α f

def positives : Finset (Dual K (diagonalLie B)) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ a p.1 < a p.2).image
    (fun p ↦ root B p.1 p.2)

theorem positive_iff (α : Dual K (diagonalLie B)) : Positive B a α ↔
    ∃ i j, a i < a j ∧ root B i j = α := by
  constructor
  · rintro ⟨ha, f, hf, h⟩
    obtain ⟨i, j, hij, e, he⟩ := h.position ha
    have hl : a i ≤ a j := le_of_not_gt fun ht ↦ he ((mem_triangular B a _).mp hf i j ht)
    exact ⟨i, j, lt_of_le_of_ne hl (a.injective.ne hij), e.symm⟩
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨root_ne_zero B (fun e ↦ h.ne (congrArg a e)), _,
      (unit_mem_iff B a i j).mpr h.le, matrixUnit_root B i j⟩

theorem positives_complete (α : Dual K (diagonalLie B)) :
    α ∈ positives B a ↔ Positive B a α := by
  simp [positives, positive_iff]

theorem positive_root_iff [CharZero K] (i j : Fin n) :
    Positive B a (root B i j) ↔ a i < a j := by
  rw [positive_iff]
  constructor
  · rintro ⟨k, l, h, e⟩
    obtain ⟨rfl, rfl⟩ := root_injective B (fun eq ↦ h.ne (congrArg a eq)) e
    exact h
  · exact fun h ↦ ⟨i, j, h, rfl⟩

def corootMap : Dual K (diagonalLie B) →ₗ[K] diagonalLie B :=
  (diagonalEquiv B).symm.toLinearMap.comp (LinearMap.pi fun i ↦
    (Module.Dual.eval K (diagonalLie B)) (basisAxis B i))

theorem corootMap_apply (α : Dual K (diagonalLie B)) (k : Fin n) :
    coordinate B k (corootMap B α) = α (basisAxis B k) :=
  congrFun ((diagonalEquiv B).apply_symm_apply (fun i ↦ α (basisAxis B i))) k

theorem corootMap_root (i j : Fin n) :
    corootMap B (root B i j) = dualRoot B i j := by
  apply (diagonalEquiv B).injective
  funext k
  change coordinate B k _ = coordinate B k _
  rw [corootMap_apply, root_apply, dualRoot, map_sub]
  simp only [coordinate_axis, eq_comm]

end BMSZ.Counting.Symmetric.Marked.Cartan
