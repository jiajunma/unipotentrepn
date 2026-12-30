import CombUnipotent.AC.RightSymbols

/-! # The coefficient criterion for all degrees of a right ideal -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Polynomial Saturation.Rees
open scoped Classical

variable {k D : Type} [Field k] [Ring D] [Algebra k D]
  (F : ℕ → Submodule k D) [SetLike.GradedMonoid F] (h : Monotone F) (H : Submodule Dᵐᵒᵖ D)

include h in
theorem coefficient_choice (p : ring F) (i : ℕ)
    (hp : ∃ y ∈ previous F i, p.val.coeff i - y ∈ H) :
    ∃ x ∈ H, x ∈ F i ∧ p.val.coeff i - x ∈ previous F i ∧ (p.val.coeff i = 0 → x = 0) := by
  by_cases he : p.val.coeff i = 0
  · exact ⟨0,H.zero_mem,(F i).zero_mem,by rw [he,sub_zero]; exact Submodule.zero_mem _,fun _ ↦ rfl⟩
  obtain ⟨y,hy,ey⟩ := hp
  exact ⟨_,ey,(F i).sub_mem (p.prop i) (previous_le F h i hy),
    by rwa [sub_sub_cancel],fun e ↦ (he e).elim⟩

variable (comm : ∀ x y : Reduction F h, x*y = y*x)

/-- The criterion applies to arbitrary finite sums, without a common degree. -/
theorem symbol_membership (p : ring F) :
    quotient F h p ∈ symbolIdeal F h H comm ↔
      ∀ i, ∃ y ∈ previous F i, p.val.coeff i - y ∈ H := by
  constructor
  · rintro ⟨q,hq,he⟩ i
    exact ⟨_,(reduction_eq F h p q).mp he.symm i,by rw [sub_sub_cancel]; exact hq i⟩
  intro hp
  choose x hx hx' hd hz using fun i ↦ coefficient_choice F h H p i (hp i)
  obtain ⟨q,eq,hq⟩ := finite_representative H p.val x hx hz
  have hm : q ∈ ring F := fun i ↦ by rw [eq]; exact hx' i
  refine ⟨⟨q,hm⟩,hq,Eq.symm ((reduction_eq F h _ _).mpr ?_)⟩
  intro i
  change p.val.coeff i - q.coeff i ∈ _
  rw [eq]
  exact hd i

theorem symbol_test (p : ring F) :
    quotient F h p ∈ symbolIdeal F h H comm ↔ p.val.coeff 0 ∈ H ∧
      ∀ i, ∃ y ∈ F i, p.val.coeff (i+1) - y ∈ H := by
  rw [symbol_membership]
  constructor
  · intro hp
    obtain ⟨y,hy,ey⟩ := hp 0
    rw [show y = 0 from hy,sub_zero] at ey
    exact ⟨ey,fun i ↦ hp (i+1)⟩
  rintro ⟨h0,hs⟩ (_|i)
  · exact ⟨0,Submodule.zero_mem _,by rwa [sub_zero]⟩
  exact hs i

end BMSZ.AC.IdealTransfer
