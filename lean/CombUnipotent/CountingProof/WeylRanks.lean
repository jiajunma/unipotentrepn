import CombUnipotent.CountingProof.WeylQuotient

/-!
# Ranks in the bad Weyl factor, Counting (8.6)–(8.8) and page 59
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit DualPart

variable {μ : YoungDiagram} {xs : DualPart} {s : Kind}

/-- The pair of (8.6), (8.7) with the GL orbit given as a diagram. -/
def shapes (μ : YoungDiagram) : Weyl.Pair := (half μ true,half μ false)

def rank (u : Weyl.Pair) := u.1.card + u.2.card

theorem rank_shapes (μ : YoungDiagram) : rank (shapes μ) = μ.card := by
  let N := μ.rowLen 0 + (half μ true).rowLen 0 + (half μ false).rowLen 0
  simp only [rank,shapes,YoungDiagram.card]
  rw [LayerCuts.card_cols _ (show (half μ true).rowLen 0 ≤ N by unfold N; omega),
    LayerCuts.card_cols _ (show (half μ false).rowLen 0 ≤ N by unfold N; omega),
    LayerCuts.card_cols _ (show μ.rowLen 0 ≤ N by unfold N; omega),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [left_col,right_col]
  omega

theorem diagonal_iff (μ : YoungDiagram) :
    (shapes μ).1 = (shapes μ).2 ↔ ∀ j, μ.colLen j % 2 = 0 := by
  constructor
  · intro he j
    have ht := congrArg (fun t : YoungDiagram ↦ t.colLen j) he
    simp only [shapes,left_col,right_col] at ht
    omega
  · intro hh
    ext ⟨i,j⟩
    have := hh j
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,shapes,left_col,right_col]
    omega

theorem even_half (h : Uniform μ s) (ho : odd s = false) :
    (shapes μ).1 = (shapes μ).2 ∧ 2 * (shapes μ).1.card = μ.card := by
  have hd := (diagonal_iff _).mpr fun j ↦ by
    rcases h j with hz|he
    · rw [hz]
    · rw [he,ho]; rfl
  refine ⟨hd,?_⟩
  rw [two_mul,← rank_shapes μ,rank,← hd]

theorem bad_rank (h : DualOrbit xs (root s)) :
    rank (shapes (badDiagram h)) = nb xs s := by
  exact (rank_shapes _).trans (card_diagram h.gl_sorted)

/-- The two entries in the D* proof of Proposition 8.6 are equal
and have size nb/2. Duplicating the full GL diagram gives size 2nb. -/
theorem label_Dstar (h : DualOrbit xs (root .Dstar)) :
    let μ := badDiagram (s := .Dstar) h
    (shapes μ).1 = (shapes μ).2 ∧
    2 * (shapes μ).1.card = nb xs .Dstar ∧
    rank (μ,μ) = 2 * nb xs .Dstar ∧
    (rank (μ,μ) = nb xs .Dstar ↔ nb xs .Dstar = 0) := by
  have he : Uniform (badDiagram (s := .Dstar) h) .Dstar :=
    uniform h.gl_sorted (valid_gl h)
  obtain ⟨hd,hc⟩ := even_half he rfl
  have hm : (badDiagram (s := .Dstar) h).card = nb xs .Dstar :=
    (rank_shapes _).symm.trans (bad_rank h)
  refine ⟨hd,hc.trans hm,?_,?_⟩ <;> dsimp only [rank] <;> omega

theorem example_rank :
    good [3,2,2,1] .Dstar = [3,1] ∧ bad [3,2,2,1] .Dstar = [2] ∧
    nb [3,2,2,1] .Dstar = 2 ∧ 2 * nb [3,2,2,1] .Dstar = 4 := by decide

end BMSZ.Counting.Bad
