import CombUnipotent.Cell.Runners

/-! # The mixed Springer label in Counting (8.11) and (8.12) -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit

variable {xs ys : DualPart} {γ : RootType} {P : Weyl.Pair}

theorem left_join (γ : RootType) (P : Weyl.Pair) (μ : YoungDiagram) (j : ℕ) :
    leftRun γ (joinRows P (Bad.shapes μ)) j =
      leftRun γ P j + 2 * (μ.rowLen (2*j) : ℤ) := by
  simp only [leftRun,joinRows,runner,addRows_row,(bad_shape μ j).1]
  omega

theorem right_join (γ : RootType) (P : Weyl.Pair) (μ : YoungDiagram) (j : ℕ) :
    rightRun γ (joinRows P (Bad.shapes μ)) j =
      rightRun γ P j + 2 * (μ.rowLen (2*j+1) : ℤ) := by
  simp only [rightRun,joinRows,runner,addRows_row,(bad_shape μ j).2]
  omega

theorem RunnerMatch.join (h : RunnerMatch γ xs P) (μ : YoungDiagram)
    (hb : ∀ j, μ.rowLen (2*j+skip γ) = μ.rowLen (2*j+skip γ+1))
    (hy : ∀ i, width ys i = width xs i + 2*μ.rowLen i) :
    RunnerMatch γ ys (joinRows P (Bad.shapes μ)) := by
  have ha (i : ℕ) : beta ys i = beta xs i + 2*(μ.rowLen i : ℤ) := by
    rw [beta,beta,hy]
    omega
  constructor
  · intro he
    rw [ha,left_join,h.head he]
  · intro j
    have hk := skip_le γ
    have hw (i : ℕ) (hi : 2*j+skip γ ≤ i) (ht : i ≤ 2*j+skip γ+1) :
        μ.rowLen i = μ.rowLen (2*j+skip γ) := by
      rcases (show i = 2*j+skip γ ∨ i = 2*j+skip γ+1 by omega) with rfl|rfl
      · rfl
      · exact (hb j).symm
    rw [ha,ha,left_join,right_join,← hb,hw (2*(j+skip γ)) (by omega) (by omega),
      hw (2*j+1) (by omega) (by omega)]
    exact (h.step j).add _

/-- The good special pair plus the two diagrams of (8.6)–(8.7).
The very even label, if present, is extra data on the SO side. -/
def springerPair (h : DualOrbit xs γ) : Weyl.Pair :=
  joinRows (shapes (goodRows xs γ) γ ∅) (Bad.shapes (diagram (glColumns xs γ) h.gl_sorted))

theorem mixed_match (h : DualOrbit xs γ) : RunnerMatch γ (bvFull xs γ) (springerPair h) := by
  apply (good_match h.good).join
  · intro j
    rw [row_diagram,row_diagram]
    apply no_break
    intro x hx
    have hm := (h.gl x hx).2
    have hk : badParity γ = skip γ := by cases γ <;> rfl
    rw [hk] at hm
    have := skip_le γ
    omega
  · intro i
    rw [← row_diagram (bvFull_sorted xs h.sorted γ),h.row]
    exact congrArg (· + 2*(diagram (glColumns xs γ) h.gl_sorted).rowLen i)
      (row_diagram (bvCols_spec h.good).sorted i)

/-- After fixing the order of the two runners, the two-quotient of
the actual BV dual is *precisely* the sum of the special pairs. -/
theorem springer_iff (h : DualOrbit xs γ) :
    TwoQuotient γ (bvFull xs γ) P ↔ P = springerPair h :=
  ⟨fun hp ↦ hp.unique (mixed_match h).quotient,fun hp ↦ hp.symm ▸ (mixed_match h).quotient⟩


def singleRow (n : ℕ) : YoungDiagram :=
  diagram (List.replicate n 1) (List.Pairwise.sortedGE (List.pairwise_replicate.mpr (.inr le_rfl)))

theorem units_width (n i : ℕ) : width (List.replicate n 1) i = if i = 0 then n else 0 := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [List.replicate_succ,width_cons,ih]; split_ifs <;> omega

theorem singleRow_len (n i : ℕ) : (singleRow n).rowLen i = if i = 0 then n else 0 := by
  rw [singleRow,row_diagram,units_width]

theorem empty_len (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  simp

/-- The regular type B orbit in every rank has the trivial label. -/
theorem B_regular (n : ℕ) :
    TwoQuotient .Bplus (List.replicate (2*n+1) 1) (singleRow n,⊥) := by
  apply RunnerMatch.quotient
  constructor
  · intro _
    simp [beta,leftRun,runner,origin,singleRow_len,units_width]
  · intro j
    simp [beta,leftRun,rightRun,runner,origin,skip,oddRows,singleRow_len,empty_len,
      units_width,SamePair]; omega

/-- The zero type B orbit in every rank has the sign label. -/
theorem B_zero (n : ℕ) :
    TwoQuotient .Bplus [2*n+1] (⊥,diagram [n] (by simp; exact List.Pairwise.nil.sortedGE)) := by
  have hw (i : ℕ) : width [] i = 0 := rfl
  apply RunnerMatch.quotient
  constructor
  · intro _
    simp [beta,leftRun,runner,origin,empty_len,hw]
  · intro j
    simp [beta,leftRun,rightRun,runner,origin,skip,oddRows,empty_len,hw,SamePair]
    split_ifs <;> omega

end BMSZ.Counting.Symbols
