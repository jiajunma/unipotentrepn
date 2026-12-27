import CombUnipotent.Cartans.RealParameterTensorTransfer

/-! # The positive expansion (4.12) from the Vogan wall formula -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
  {b : Basis I ℂ V} {x : V} {i : I} {L : List I}

/-- Formula (4.9) or (4.11) at a regular dominant point. The list is the
projection of the composition series onto this infinitesimal character. -/
structure Vogan (b : Basis I ℂ V) (x : V) (i : I) (L : List I) : Prop where
  twice : L.count i = 2
  formula : x = (L.map b).sum - b i

theorem counted (b : Basis I ℂ V) (L : List I) (j : I) :
    b.repr (L.map b).sum j = (L.count j : ℂ) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,map_add,add_apply,b.repr_self_apply,ih,List.count_cons]
    by_cases h : i = j
    · simp [h,add_comm]
    · simp [h]

namespace Vogan

variable (v : Vogan b x i L)
include v

theorem original : i ∈ L := List.count_pos_iff.mp (by rw [v.twice]; exact Nat.zero_lt_succ _)

theorem positive : x = ((L.erase i).map b).sum := by
  rw [v.formula, ((List.perm_cons_erase v.original).map b).sum_eq, List.map_cons, List.sum_cons,
    add_sub_cancel_left]

theorem coefficient (j : I) : b.repr x j = ((L.erase i).count j : ℂ) := by
  rw [v.positive,counted]

theorem own : b.repr x i = 1 := by
  rw [v.coefficient,List.count_erase_self,v.twice]
  norm_num

theorem support (j : I) : b.repr x j ≠ 0 ↔ j ∈ L := by
  by_cases h : j = i
  · subst j
    rw [v.own]
    exact iff_of_true one_ne_zero v.original
  · rw [v.coefficient,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,List.count_pos_iff,
      List.mem_erase_of_ne h]

/-- Arrange the remaining terms with the distinguished term last, as in (4.12). -/
theorem last : ∃ K : List I, i ∉ K ∧ x = (K.map b).sum + b i ∧ (K ++ [i]).Perm (L.erase i) := by
  have he : (L.erase i).count i = 1 := by rw [List.count_erase_self,v.twice]
  have h : i ∈ L.erase i := List.count_pos_iff.mp (by rw [he]; exact Nat.zero_lt_succ _)
  refine ⟨(L.erase i).erase i,?_,?_,?_⟩
  · rw [← List.count_pos_iff,List.count_erase_self,he]
    exact Nat.lt_irrefl _
  · rw [v.positive, ((List.perm_cons_erase h).map b).sum_eq,List.map_cons,List.sum_cons,add_comm]
  · exact (List.perm_append_singleton _ _).trans (List.perm_cons_erase h).symm

end Vogan

end BMSZ.Counting.Continuation.Wall
