import CombUnipotent.Specht.SubsetPositive
import CombUnipotent.Specht.EraseCorner

/-! # Two opposite inequalities for the degrees of Specht modules -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation

theorem row_pos (i : Fin a ↪ Fin n) (s : Tableau a P) (Q : YoungDiagram) (hq : Q ∈ level n)
    (h : Horizontal P Q) : 0 < rowMult i (spechtRep s) Q := by
  let t := canonicalTableau Q (mem_level.mp hq)
  rw [rowMult_eq i _ t]
  exact row_space_pos i (spechtRep s) (spechtRep t) (row_restriction s t h i)

theorem up_degree_le (hp : P.card ≤ n) :
    (∑ Q ∈ up P n, degree Q) ≤ n.choose P.card * degree P :=
  rowLower _ _ (row_pos (Fin.castLEEmb hp) (canonicalTableau P rfl))

/-- For a single removed letter there is no action on its complement. -/
theorem down_pos (i : Fin a ↪ Fin n) (t : Tableau n Q) (P : YoungDiagram) (hp : P ∈ level a)
    (h : Horizontal P Q) :
    0 < mult ((spechtRep t).comp (Perm.viaEmbeddingHom i)) P := by
  let s := canonicalTableau P (mem_level.mp hp)
  rw [mult_dual _ s]
  exact fixed_space_pos i (spechtRep s) (spechtRep t) (row_restriction s t h i)

theorem previous_degree_le (hq : Q.card = n+1) :
    (∑ P ∈ previous Q, degree P) ≤ degree Q := by
  rw [previous_as_down hq,degree_eq (canonicalTableau Q hq)]
  exact lower_dim (A := fun P ↦ Horizontal P Q)
    (down_pos (Fin.castLEEmb (Nat.le_succ n)) (canonicalTableau Q hq))

end BMSZ.Counting.Pieri
