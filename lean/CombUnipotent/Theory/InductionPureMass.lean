import CombUnipotent.Theory.ReductionWeight
import CombUnipotent.Theory.InductionWallSquare

/-! # The multiplicity-one argument of Counting Proposition 9.3 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open scoped TensorProduct

namespace Langlands

open PacketWeight

variable {I Ω : Type} {w : I →₀ ℕ} {C : I → Ω →₀ ℕ} {o : Ω}

/-- The pure induction has a single wavefront orbit with coefficient
one. Every constituent contributes to the top-dimensional cycle. -/
theorem pure_atom (top : ∀ i ∈ w.support, C i ≠ 0)
    (one : w.sum (fun i m ↦ m • C i) = atom o) :
    ∃ i, w = atom i ∧ C i = atom o := by
  have eval (y : Ω) :
      (∑ i ∈ w.support, w i * C i y) = if y = o then 1 else 0 := by
    have h := DFunLike.congr_fun one y
    simpa only [Finsupp.sum,sum_apply,smul_apply,
      smul_eq_mul,atom,Finsupp.single_apply] using h
  have pos (i : I) (hi : i ∈ w.support) : 0 < C i o := by
    obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr (top i hi)
    have hp : 0 < ∑ j ∈ w.support, w j * C j y :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨i,hi,Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy))⟩
    rw [eval] at hp
    split at hp
    · subst y
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
    · contradiction
  have hn : w ≠ 0 := by
    intro h
    have := eval o
    simp [h] at this
  have hp : 0 < w.sum (fun _ n ↦ n) :=
    Finset.sum_pos (fun _ h ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))
      (Finsupp.support_nonempty_iff.mpr hn)
  have hl : w.sum (fun _ n ↦ n) ≤ 1 := by
    have h := eval o
    rw [ite_eq_left rfl] at h
    exact le_trans (Finset.sum_le_sum (s := w.support)
      (fun i hi ↦ Nat.le_mul_of_pos_right (w i) (pos i hi))) h.le
  obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff w).mp (le_antisymm hl hp)
  refine ⟨i,hi,?_⟩
  rwa [hi,Finsupp.sum_single_index (by simp),one_smul] at one

end Langlands

end BMSZ.Theory
