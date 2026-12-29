import CombUnipotent.CountingProof.DualTriple

/-! # The diagram of a nilpotent element in the standard representation

Power ranks determine a unique list of positive rows, even if
the intermediate column list has zero entries at the end. This
uses no classification or choice of a nilpotent orbit among
those with the same diagram.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

variable {X : lie D} {ys : DualPart}

theorem rows_exist (h : IsNilpotent X.val) : ∃ xs, Rows X xs := by
  obtain ⟨l, hl⟩ := h
  let μ := diagram (jordanColumns X.val l) (jordan_sorted X.val l)
  have hc : HasColumns X.val μ.colLens := by
    intro r
    induction r with
    | zero =>
      rw [List.drop_zero, YoungDiagram.sum_colLens_eq_card, rank_zero]
      exact ((card_diagram (jordan_sorted X.val l)).trans (nilpotent_columns hl).size).symm
    | succ r ih =>
      rw [rank_step, drop_step, YoungDiagram.colLens_getD] at ih
      have hu : μ.colLen r = column X.val r :=
        (column_diagram (jordan_sorted X.val l) r).trans (nilpotent_column hl r)
      rw [hu] at ih
      exact Nat.add_left_cancel ih
  refine ⟨μ.transpose.colLens, μ.transpose.colLens_sorted, μ.transpose.pos_of_mem_colLens,
    (Neutral.ranks_of_rows μ.transpose.colLens_sorted X.val).mp ?_⟩
  rw [diagram, YoungDiagram.ofColLens_colLens, YoungDiagram.transpose_transpose]
  exact hc

theorem Rows.unique (h : Rows X xs) (k : Rows X ys) : xs = ys := by
  have he : (diagram xs h.sorted).transpose = (diagram ys k.sorted).transpose := by
    refine SetLike.ext fun ⟨i,j⟩ ↦ ?_
    have hu := h.columns.unique k.columns j
    rw [YoungDiagram.colLens_getD, YoungDiagram.colLens_getD] at hu
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hu]
  have he' := congrArg YoungDiagram.transpose he
  rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose] at he'
  have he'' := congrArg YoungDiagram.colLens he'
  rwa [diagram, diagram, YoungDiagram.colLens_ofColLens h.positive,
    YoungDiagram.colLens_ofColLens k.positive] at he''

theorem triple_has_rows (A : Triple D) : ∃! xs, Rows A.E xs := by
  obtain ⟨xs, h⟩ := rows_exist (nilpotent A)
  exact ⟨xs, h, fun _ k ↦ k.unique h⟩

theorem principal_sorted (n : ℕ) (f : Family) : (principalRows n f).SortedGE := by
  cases f with
  | classical s =>
    cases s <;> by_cases h : n = 0 <;>
      simp [principalRows, h, List.sortedGE_iff_pairwise] <;> omega
  | _ => by_cases h : n = 0 <;> simp [principalRows, h, List.sortedGE_iff_pairwise]

/-- Principal Jordan data in the standard representation, including type D. -/
def Principal (P : Triple D) : Prop := Rows P.E (principalRows n f)

theorem principal_iff (P : Triple D) : Principal P ↔
    ∀ r : ℕ, powerRank P.E.val r = ((principalRows n f).map (· - r)).sum :=
  ⟨fun h ↦ Rows.ranks h, fun h ↦ ⟨principal_sorted n f,
    fun d hd ↦ (principal_rows_parity n f d hd).1, h⟩⟩

end BMSZ.Counting.DualGroup
