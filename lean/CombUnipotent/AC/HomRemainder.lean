import CombUnipotent.AC.HomBlock

/-!
# The terms discarded by a relative highest coefficient

A last-row lowering letter at the left, a last-column raising letter
at the right and a shifted diagonal corner at the right are discarded.
Their linear span is stable on both sides under the smaller block.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Module Theory.Paper.JAMS.Family

namespace LastBlock

variable {n : ℕ}

variable (n) (c : ℂ)

def shiftedCorner := corner n - algebraMap ℂ (Family.linear.U (n+1)) c

def discarded : Submodule ℂ (Family.linear.U (n+1)) :=
  Submodule.span ℂ {x | (∃ i v, x = down i * v) ∨
    (∃ i v, x = v * up i) ∨ ∃ v, x = v * shiftedCorner n c}

variable {n}

theorem discard_down (i : Fin n) (v : Family.linear.U (n+1)) : down i * v ∈ discarded n c :=
  Submodule.subset_span (.inl ⟨i,v,rfl⟩)

theorem discard_up (i : Fin n) (v : Family.linear.U (n+1)) : v * up i ∈ discarded n c :=
  Submodule.subset_span (.inr (.inl ⟨i,v,rfl⟩))

theorem discard_corner (v : Family.linear.U (n+1)) : v * shiftedCorner n c ∈ discarded n c :=
  Submodule.subset_span (.inr (.inr ⟨v,rfl⟩))

theorem discard_left (a : Family.linear.U (n+1))
    (h : ∀ i v, a * (down i * v) ∈ discarded n c)
    {u : Family.linear.U (n+1)} (hu : u ∈ discarded n c) : a * u ∈ discarded n c := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨i,v,rfl⟩|⟨i,v,rfl⟩|⟨v,rfl⟩
    · exact h i v
    · rw [← mul_assoc]; exact discard_up c _ _
    rw [← mul_assoc]; exact discard_corner c _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem discard_cell_left (i j : Fin n) {u : Family.linear.U (n+1)}
    (hu : u ∈ discarded n c) : cell i j * u ∈ discarded n c := by
  refine discard_left c _ ?_ hu
  intro a v
  rw [← mul_assoc,cell_down,sub_mul,mul_assoc]
  apply Submodule.sub_mem _ (discard_down c _ _)
  split
  · exact discard_down c _ _
  rw [zero_mul]
  exact Submodule.zero_mem _

theorem discard_corner_left {u : Family.linear.U (n+1)}
    (hu : u ∈ discarded n c) : corner n * u ∈ discarded n c := by
  refine discard_left c _ ?_ hu
  intro a v
  rw [← mul_assoc,corner_down,add_mul,mul_assoc]
  exact Submodule.add_mem _ (discard_down c _ _) (discard_down c _ _)

theorem discard_cell_right (i j : Fin n) {u : Family.linear.U (n+1)}
    (hu : u ∈ discarded n c) : u * cell i j ∈ discarded n c := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a,v,rfl⟩|⟨a,v,rfl⟩|⟨v,rfl⟩
    · rw [mul_assoc]; exact discard_down c _ _
    · rw [mul_assoc,up_cell,mul_sub,← mul_assoc]
      apply Submodule.sub_mem _ (discard_up c _ _)
      split
      · exact discard_up c _ _
      rw [mul_zero]
      exact Submodule.zero_mem _
    have h : shiftedCorner n c * cell i j = cell i j * shiftedCorner n c := by
      rw [shiftedCorner,sub_mul,mul_sub,corner_cell,Algebra.commutes]
    rw [mul_assoc,h,← mul_assoc]
    exact discard_corner c _
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

end LastBlock

end BMSZ.AC.TypeA
