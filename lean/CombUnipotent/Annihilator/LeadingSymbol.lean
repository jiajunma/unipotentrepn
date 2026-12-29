import CombUnipotent.Annihilator.WeightSymbols
import CombUnipotent.Annihilator.SymbolExtension

/-! # The leading symbol of the highest coefficient map -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {ι : Type} (b : Basis ι ℂ B.b)

theorem unshifted :
    D.shifted (R.triangularBasis b) (R.shiftFor b R.rho) =
      D.gen ∘ R.triangularBasis b := by
  funext i
  have hi : R.shiftFor b R.rho i = 0 := by
    cases i <;> simp [shiftFor]
  rw [LieData.shifted,LieData.letter,hi,map_zero,sub_zero]
  rfl

theorem ordered_projection (s : Multiset R.positive) (m : Multiset ι) :
    word (R.generatorSymbol ∘ R.triangularBasis b) (Word.pair (s,m)) =
      (if s = 0 then (1 : B.Weight → ℂ) else 0) *
        word B.weightEval (m.toList.map (B.pr ∘ b)) := by
  rw [Word.pair_word]
  congr 1
  · have he (a : R.positive) :
        (R.generatorSymbol ∘ R.triangularBasis b) (.inr a) = 0 := by
      rw [Function.comp_apply,R.triangular_eq]
      change B.weightEval (R.cartanProjection (R.negative a)) = _
      rw [R.project_negative,map_zero]
    simp only [he]
    by_cases hs : s = 0
    · simp [hs,word]
    rw [ite_eq_right hs]
    have hn : s.toList ≠ [] := fun h ↦ hs (by simpa [h] using (Multiset.coe_toList s).symm)
    cases e : s.toList with
    | nil => exact (hn e).elim
    | cons => rw [word_cons,zero_mul]
  · have he (i : ι) : (R.generatorSymbol ∘ R.triangularBasis b) (.inl i) =
        B.weightEval (B.pr (b i)) := by
      rw [Function.comp_apply,R.triangular_eq]
      change B.weightEval (R.cartanProjection (b i).val) = _
      rw [R.project_borel]
    simp only [he,word,List.map_map,Function.comp_def]

variable {t : Dual ℂ (B.Weight → ℂ)} {d : ℕ}

theorem ordered_top (h : Short t d) (s : Multiset R.positive) (m : Multiset ι)
    (hl : (Word.pair (s,m)).length ≤ d) :
    t (R.topMap b (word (D.gen ∘ R.triangularBasis b) (Word.pair (s,m)))) =
      t (word (R.generatorSymbol ∘ R.triangularBasis b) (Word.pair (s,m))) := by
  rw [R.ordered_projection,← R.unshifted b,← Word.basis_eq _ _ B.reductive _ Word.pair_bijective]
  change t (R.topMap b (R.splitBasis b R.rho (s,m))) = _
  rw [R.topMap_ordered]
  by_cases hs : s = 0
  · subst s
    simpa [word] using h.discard_shift R.rho (m.toList.map (B.pr ∘ b)) []
      (by simpa [Word.pair] using hl)
  rw [ite_eq_right hs,zero_mul,zero_mul]

theorem leading_symbol (h : Short t d) (l : List D.L) (hl : l.length ≤ d) :
    t (R.topMap b (word D.gen l)) = t (word R.generatorSymbol l) := by
  refine Word.extend_word (t.comp (R.topMap b)) t d (R.triangularBasis b)
    D.gen R.generatorSymbol ?_ l hl
  refine Word.ordered_symbol _ _ _ _ _ ?_ ?_ Word.pair Word.pair_bijective.2 ?_
  · rw [← R.unshifted b]
    exact Word.swap_letters _ _
  · exact h.pullback (R.cartanProjection ∘ R.triangularBasis b)
  rintro ⟨s,m⟩
  exact R.ordered_top b h s m

end Flag.Roots
end BMSZ.Counting.Continuation.AV
