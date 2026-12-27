import CombUnipotent.Cartans.StarCharts

/-! # The ranks and diagonal conditions needed for each Cartan comparison -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s)) (i : Branch)

abbrev rightPair {xs : DualPart} {s : Kind} (u : Choices xs s) :=
  shapes (good xs s) (root s) u.val

/-- Write a repeated entry literally twice when the factor is even.
This keeps the group of the inducing data independent of the good label. -/
def leftPair : Pair :=
  if Bad.odd s then Bad.shapes (badDiagram h)
  else (Bad.half (badDiagram h) true,Bad.half (badDiagram h) true)

theorem left_eq : leftPair h = Bad.shapes (badDiagram h) := by
  unfold leftPair
  split
  · rfl
  · next hn => exact Prod.ext rfl (diagonal_input h (by simpa using hn))

theorem ranks (u : Choices xs s) :
    Ranked (Bpart xs s) (leftPair h) ∧ Ranked (Gpart xs s) (rightPair u) := by
  have he : occurs (good xs s) (root s) (rightPair u) := ⟨u,(tag_eq _ .I _ _).mp rfl⟩
  have hj : Symbols.joint (Bpart xs s) (Gpart xs s) (leftPair h) (rightPair u) = 1 := by
    rw [joint_value h]
    exact ite_eq_left ⟨(left_eq h).symm,he⟩
  obtain ⟨hp,hq,_⟩ := joint_pos (hj ▸ one_ne_zero)
  exact ⟨hp,hq⟩

theorem left_rank : Ranked (Bpart xs s) (leftPair h) :=
  (ranks h (trivialSelection _ _)).1

include h in
theorem right_rank (u : Choices xs s) : Ranked (Gpart xs s) (rightPair u) := (ranks h u).2

theorem good_D_off (h : DualOrbit xs (root .Dstar)) (u : Choices xs .Dstar) :
    ¬Split (Gpart xs .Dstar) (rightPair u) := by
  rintro ⟨_,he,hp⟩
  by_cases hn : good xs .Dstar = []
  · have hz := (D_zero_iff (show OrbitInput (good xs .Dstar) .D from h.good) u).mpr hn
    exact hp (Nat.add_eq_zero_iff.mp hz).1
  have hl := left_higher_D (show OrbitInput (good xs .Dstar) .D from h.good) hn u.val u.val
  exact hl.ne ((congrArg (fun P : YoungDiagram ↦ P.colLen 0) he).symm)

abbrev selectedRep (u : Choices xs s) :=
  item (left_rank h) (right_rank h u) (changed xs s i) false i (goodBranch (good xs s))

theorem selected_char {G H L : Type} [Group G] [Group H] [Finite G] [Fintype L]
    {φ : H →* G} (D : Coordinates φ xs s) (S : Resolution G L) (l : L)
    (u : Choices xs s) (he : D.code S i l = parameter h i u) :
    (D.pull S l).character = (selectedRep h i u).character := by
  apply (D.code_iff S i l (left_rank h) (right_rank h u) _ _).mp
  rw [left_eq]
  exact he

end BMSZ.Counting.Cartans
