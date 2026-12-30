import CombUnipotent.Theory.JAMSDualDescent

/-! # The two signs of the extremal continuous dual weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis Highest Minimal

variable {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n}

theorem reverse_gap (ht : blockSum E b = -blockSum E a)
    (hg : ∀ r, DualWeight (blockSum E a) r → ((max p q : ℕ) : ℝ) / 2 ≤ |r|) :
    ∀ r, DualWeight (blockSum E b) r → ((max q p : ℕ) : ℝ) / 2 ≤ |r| := by
  intro r hr
  have h := dual_weight_neg hr
  rw [ht, neg_neg] at h
  simpa only [max_comm q p, abs_neg] using hg _ h

/-- Descend in the orientation of the initial weight. The input form
may depend on the weight and need only have one positive diagonal value. -/
theorem extremal_block_weight (hn : 3 ≤ p + q)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (ht : blockSum E b = -blockSum E a) (he : Relations E)
    (hc : ∀ i j, Continuous (E i j)) (hm : Minors (unshift E))
    (hf : ∀ r, DualWeight (blockSum E a) r → ∃ B : Positive.Form V,
      (∀ x, Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧
      BlockAdjoints E a B ∧ BlockAdjoints E b B ∧
      ∀ x y, B x (blockSum E a y) = (r : ℂ) * B x y)
    (hw : ∃ r, DualWeight (blockSum E a) r) :
    let t := ((max p q : ℕ) : ℝ) / 2
    ∃ L : V →L[ℂ] ℂ, (∃ x, L x ≠ 0) ∧
      (((∀ x, L (blockSum E a x) = (t : ℂ) * L x) ∧ ∀ i j x, L (E (a i) (b j) x) = 0) ∨
       ((∀ x, L (blockSum E a x) = ((-t : ℝ) : ℂ) * L x) ∧ ∀ i j x, L (E (b i) (a j) x) = 0)) := by
  have hg (r : ℝ) (h : DualWeight (blockSum E a) r) : ((max p q : ℕ) : ℝ) / 2 ≤ |r| := by
    obtain ⟨B, hp, hx, had, hbd, hr⟩ := hf r h
    exact block_weight_gap hn ha hb ht hm B hp hx had hbd hr
  obtain ⟨r, hr⟩ := hw
  rcases one_side_weight (hg _ hr) with h | h
  · obtain ⟨L, hL, hw, hz⟩ := reach_endpoint hn ha hab ht he hc hm hg h hr
    exact ⟨L, hL, Or.inl ⟨hw, hz⟩⟩
  · have h' := dual_weight_neg hr
    rw [← ht] at h'
    have ht' : blockSum E a = -blockSum E b := by rw [ht, neg_neg]
    rw [max_comm] at h
    obtain ⟨L, hL, hw, hz⟩ := reach_endpoint (p := q) (q := p) (by omega) hb
      (fun i j ↦ (hab j i).symm) ht' he hc hm (reverse_gap ht hg) h h'
    rw [max_comm q p] at hw
    refine ⟨L, hL, Or.inr ⟨?_, hz⟩⟩
    rw [ht']
    exact opposite_dual_weight L _ _ hw

end BMSZ.Theory.Paper.JAMS
