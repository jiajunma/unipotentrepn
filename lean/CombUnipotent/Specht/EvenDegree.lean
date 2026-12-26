import CombUnipotent.Specht.EvenNeighbours

/-! # Dimension of the sum of the even-row Specht modules -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

def evenLevel (n : ℕ) := (level n).filter EvenRows
def evenDegree (n : ℕ) := ∑ P ∈ evenLevel n, degree P

@[simp] theorem mem_even : P ∈ evenLevel n ↔ P.card = n ∧ EvenRows P := by simp [evenLevel]

theorem even_adjacent (hq : Q.card = n + 1) :
    #((evenLevel (n+2)).filter (Horizontal Q)) =
      #((evenLevel n).filter fun P ↦ Horizontal P Q) := by
  have hi (R) (hr : R ∈ (evenLevel (n+2)).filter (Horizontal Q)) :
      round Q true = R := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨hc,h⟩ := mem_even.mp hr
    exact round_up h (horizontal_cells.mp he).1 (by omega)
  refine card_bij (fun _ _ ↦ round Q false) ?_ ?_ ?_
  · intro R hr
    have hs := round_size Q
    rw [hi R hr] at hs
    have := (mem_even.mp (mem_filter.mp hr).1).1
    exact mem_filter.mpr ⟨mem_even.mpr ⟨by omega,even_round _ _⟩,singleton_strip
      (round_le Q) (by omega)⟩
  · exact fun R hr S hs _ ↦ (hi R hr).symm.trans (hi S hs)
  · intro P hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hc,h⟩ := mem_even.mp hp
    have hP := round_down h (horizontal_cells.mp he).1 (by omega)
    have hs := round_size Q
    rw [hP] at hs
    exact ⟨round Q true,mem_filter.mpr ⟨mem_even.mpr ⟨by omega,even_round _ _⟩,
      singleton_strip (le_round Q) (by omega)⟩,hP⟩

theorem even_step (n : ℕ) :
    evenDegree (n+2) = (n+1) * evenDegree n := by
  have hu (P) (hp : P ∈ evenLevel n) :
      (∑ Q ∈ up P (n+1), degree Q) = (n+1) * degree P := by
    have := (mem_even.mp hp).1
    rw [up_degree (by omega),this,Nat.choose_succ_self_right]
  have hd (R) (hr : R ∈ evenLevel (n+2)) :
      degree R = ∑ Q ∈ down R (n+1), degree Q := by
    have he := (mem_even.mp hr).1
    rw [degree_branching (n+2) R (by omega) he.le,previous_as_down he]
  rw [evenDegree,sum_congr rfl hd,evenDegree,mul_sum,← sum_congr rfl hu]
  exact (switch_sum (evenLevel (n+2)) (level (n+1)) (fun R Q ↦ Horizontal Q R) degree).trans
    ((sum_congr rfl (fun Q hq ↦ congrArg (· * degree Q) (even_adjacent (mem_level.mp hq)))).trans
      (switch_sum (evenLevel n) (level (n+1)) Horizontal degree).symm)

theorem zero_degree (h : P.card = 0) : degree P = 1 := by
  let s := canonicalTableau P h
  have he := (spechtSub s).toSubmodule.finrank_le
  have hle : degree P ≤ 1 := by
    rw [degree_eq s]
    simpa [WordSpace] using he
  exact le_antisymm hle (degree_pos P)

theorem zero_even : evenDegree 0 = 1 := by
  have hz : (⊥ : YoungDiagram).card = 0 := rfl
  have hs : evenLevel 0 = {⊥} := by
    ext P
    rw [mem_even,mem_singleton]
    constructor
    · intro h
      exact YoungDiagram.ext (card_eq_zero.mp h.1)
    · rintro rfl
      refine ⟨hz,fun i ↦ ?_⟩
      simp [YoungDiagram.rowLen_eq_card,YoungDiagram.row]
  rw [evenDegree,hs,sum_singleton,zero_degree hz]

end BMSZ.Counting.Matching
