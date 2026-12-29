import CombUnipotent.Symmetric.MarkedCrossRule
import CombUnipotent.Symmetric.MarkedStrings

/-! # Unique cross transport on both string cosets of (6.16) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.Orbit BMSZ.TypeA Roots Det

variable {n p : ℕ}

abbrev OnOrdinary (w : Fin n → ℤ) :=
  ∀ (x : Marked n) (u : Bool) (C : Fin n → Fin n → Prop) (a b : S n)
    (γ : x.Ordinary u (x.baseWeight u C w a)),
    ∃! δ : x.Ordinary u (x.baseWeight u C w b),
      x.Crossed u C w a b (x.latticeChar u) γ.atWeight δ.atWeight

abbrev OnCover (w : Fin n → ℤ) :=
  ∀ (x : Marked n) (C : Fin n → Fin n → Prop) (a b : S n)
    (γ : x.Genuine (x.baseWeight true C w a)),
    ∃! δ : x.Genuine (x.baseWeight true C w b),
      x.Crossed true C w a b (fun β ↦ (x.latticeChar true β).comp (project x))
        γ.atWeight δ.atWeight

theorem cross_coset {w : Fin n → ℤ} (h : Coset p w) : OnOrdinary w ∧ OnCover w :=
  ⟨fun _ _ _ _ b γ ↦ γ.cross_unique h b, fun _ _ _ b γ ↦ γ.cross_unique h b⟩

theorem cross_strings {xs : DualPart} (hs : xs.SortedGE) (f : Family)
    (ob : S (badRankA xs f)) (og : S (goodRankA xs f))
    (ab : Fin (badRankA xs f) → ℤ) (ag : Fin (goodRankA xs f) → ℤ) :
    let wb := stringTranslate (ob.trans (badCells hs f)) ab
    let wg := stringTranslate (og.trans (goodCells hs f)) ag
    (OnOrdinary wb ∧ OnCover wb) ∧ (OnOrdinary wg ∧ OnCover wg) := by
  obtain ⟨hb, hg⟩ := string_cosets hs f ob og ab ag
  exact ⟨cross_coset hb, cross_coset hg⟩

end BMSZ.Counting.Symmetric.Marked
