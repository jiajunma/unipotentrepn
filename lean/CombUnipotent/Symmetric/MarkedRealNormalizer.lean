import CombUnipotent.Symmetric.MarkedComplexify

/-! # Normalizers in a complex Lie algebra and its real form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
  {R : LieSubalgebra ℝ L} (A : LieSubalgebra ℝ R) (h : IsForm R)

include h

theorem mem_normalizer_iff (x y : R) :
    mix x y ∈ (complexify A).normalizer ↔ x ∈ A.normalizer ∧ y ∈ A.normalizer := by
  rw [LieSubalgebra.mem_normalizer_iff, LieSubalgebra.mem_normalizer_iff,
    LieSubalgebra.mem_normalizer_iff]
  constructor
  · intro hn
    have test (u : R) (hu : u ∈ A) : ⁅x, u⁆ ∈ A ∧ ⁅y, u⁆ ∈ A := by
      have hm := hn _ (mix_mem A hu A.zero_mem)
      rwa [mix_lie, lie_zero, lie_zero, sub_zero, zero_add, mem_iff A h] at hm
    exact ⟨fun u hu ↦ (test u hu).1, fun u hu ↦ (test u hu).2⟩
  · rintro ⟨hx, hy⟩ _ ⟨u, v, hu, hv, rfl⟩
    rw [mix_lie]
    exact mix_mem A (A.sub_mem (hx u hu) (hy v hv)) (A.add_mem (hx v hv) (hy u hu))

theorem normalizer_eq : (complexify A).normalizer = complexify A.normalizer := by
  ext z
  obtain ⟨x, y, rfl⟩ := h.parts z
  rw [mem_normalizer_iff A h, mem_iff _ h]

theorem normalizer_iff :
    A.normalizer = A ↔ (complexify A).normalizer = complexify A := by
  rw [normalizer_eq A h, (injective h).eq_iff]

end BMSZ.Counting.Symmetric.Marked.Cartan.Complexification
