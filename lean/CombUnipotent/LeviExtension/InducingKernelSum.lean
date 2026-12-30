import CombUnipotent.LeviExtension.ColumnExtraction

/-! # A common clearing power for a finite sum in the kernel -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y J : Type} [AddCommGroup Y] [Module Plane Y] {P : Submodule Plane Y}

/-- Divisibility by the transverse parameter in the lattice after clearing
is closed under arbitrary finite sums. -/
theorem kernel_sum (S : Finset J) (z : J → Y)
    (h : ∀ j ∈ S, ∃ (n : ℕ) (y : Y), y ∈ P ∧ Columns.s • y = t ^ n • z j) :
    ∃ (n : ℕ) (y : Y), y ∈ P ∧ Columns.s • y = t ^ n • ∑ j ∈ S, z j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,P.zero_mem,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨n,y,hy,he⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨m,x,hx,hf⟩ := ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    refine ⟨m+n,t ^ m • y + t ^ n • x,P.add_mem (P.smul_mem _ hy) (P.smul_mem _ hx),?_⟩
    rw [smul_add,smul_comm Columns.s (t ^ m),smul_comm Columns.s (t ^ n),he,hf,
      ← mul_smul,← mul_smul,Finset.sum_insert hj,pow_add,smul_add,mul_comm (t ^ n) (t ^ m)]

end BMSZ.Theory.LeviExtension.CompactLift
