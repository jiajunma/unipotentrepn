import CombUnipotent.Symmetric.MarkedPeriods

/-! # The actual Jordan strings, with arbitrary numbering and lattice translation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.TypeA BMSZ.Orbit OAI.Saxl Roots Diagonal
open scoped Classical

variable {n p : ℕ} {P : YoungDiagram} {xs : DualPart}

def stringTranslate (e : Tableau n P) (a : Fin n → ℤ) (i : Fin n) :=
  stringWeight (μ := P) (e i) + 2 * a i

/-- Each numbering gives a free transitive action of the lattice on the coset. -/
theorem translates_iff (e : Tableau n P) (h : Coset p (stringWeight (μ := P)))
    (w : Fin n → ℤ) : Coset p w ↔ ∃! a, stringTranslate e a = w := by
  constructor
  · intro hw
    let a (i) := (w i - stringWeight (μ := P) (e i)) / 2
    refine ⟨a, ?_, ?_⟩
    · funext i
      have := hw i
      have := h (e i)
      unfold stringTranslate a
      omega
    · intro b hb
      funext i
      have hi := congrFun hb i
      unfold stringTranslate at hi
      unfold a
      omega
  · rintro ⟨a, rfl, _⟩ i
    have := h (e i)
    unfold stringTranslate
    omega

def badCells (hs : xs.SortedGE) (f : Family) :
    Tableau (badRankA xs f) (diagram (BMSZ.TypeA.other xs (goodBit xs.sum f)) (other_sorted hs _)) :=
  canonicalTableau _ (card_diagram _)

def goodCells (hs : xs.SortedGE) (f : Family) :
    Tableau (goodRankA xs f) (diagram (parityRows xs (goodBit xs.sum f)) (parityRows_sorted hs _)) :=
  canonicalTableau _ (card_diagram _)

theorem string_cosets (hs : xs.SortedGE) (f : Family)
    (ob : S (badRankA xs f)) (og : S (goodRankA xs f))
    (ab : Fin (badRankA xs f) → ℤ) (ag : Fin (goodRankA xs f) → ℤ) :
    Coset (goodBit xs.sum f) (stringTranslate (ob.trans (badCells hs f)) ab) ∧
    Coset (1 - goodBit xs.sum f) (stringTranslate (og.trans (goodCells hs f)) ag) := by
  obtain ⟨hb, hg⟩ := eq_6_16 hs xs.sum f
  constructor
  · intro i
    have := hb (badCells hs f (ob i))
    simp only [stringTranslate, Equiv.trans_apply]
    omega
  · intro i
    have := hg (goodCells hs f (og i))
    simp only [stringTranslate, Equiv.trans_apply]
    omega

/-- The linear tests do not require recomputing either label at the block rank. -/
theorem linear_strings (hs : xs.SortedGE) (f : Family)
    (x : Marked (badRankA xs f)) (y : Marked (goodRankA xs f))
    (ob : S (badRankA xs f)) (og : S (goodRankA xs f))
    (Cb : Fin (badRankA xs f) → Fin (badRankA xs f) → Prop)
    (Cg : Fin (goodRankA xs f) → Fin (goodRankA xs f) → Prop)
    (ab : Fin (badRankA xs f) → ℤ) (ag : Fin (goodRankA xs f) → ℤ) :
    x.circleTest false (x.shifted false false ob Cb
      (stringTranslate (ob.trans (badCells hs f)) ab)) ∧
    y.circleTest false (y.shifted false false og Cg
      (stringTranslate (og.trans (goodCells hs f)) ag)) := by
  obtain ⟨hb, hg⟩ := string_cosets hs f ob og ab ag
  exact ⟨x.linear_test _ _ _ hb, y.linear_test _ _ _ hg⟩

theorem quaternionic_ranks (h : xs.sum % 2 = 0) :
    Nonempty {x : Marked (badRankA xs .AH) // x.perfect} ∧
      Nonempty {y : Marked (goodRankA xs .AH) // y.perfect} := by
  have he := ranks_A (xs := xs) (.quaternionic h)
  simp only [h, ite_eq_right (show Family.AH ≠ .cover by decide)] at he
  rw [perfect_iff_even, perfect_iff_even]
  exact ⟨⟨badRankA xs .AH / 2, by omega⟩, ⟨goodRankA xs .AH / 2, by omega⟩⟩

end BMSZ.Counting.Symmetric.Marked
