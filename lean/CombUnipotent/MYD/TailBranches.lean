import CombUnipotent.MYD.CutSupport

/-! # The strict branch and the two active branches of the orthogonal recursion -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {b : Bool} {x y : ℕ} {τ σ ρ υ : PBP} {w v : PPSet}

theorem BDParam.tail_sum (t : BDParam dp b τ w) (s : BDParam dp b σ v) :
    τ.paperTailSignature.1 + τ.paperTailSignature.2 =
    σ.paperTailSignature.1 + σ.paperTailSignature.2 := by
  rw [τ.paperTailSignature_sum,σ.paperTailSignature_sum]
  have he := t.type.trans s.type.symm
  obtain ⟨hp,hq⟩ := t.special.same_shapes s.special he
  rcases orthogonal_cases t.orthogonal he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [τ.paperTailSymbols_length_B ha,σ.paperTailSymbols_length_B hb,
      PBP.tailLen_B,PBP.tailLen_B,hp,hq]
  · rw [τ.paperTailSymbols_length_D ha,σ.paperTailSymbols_length_D hb,
      PBP.tailLen_D,PBP.tailLen_D,hp,hq]

theorem last_mark (ht : τ.HasTail) (hu : τ.descended.depth = 0) (w : PPSet) :
    ∀ r ∈ τ.cycle w, (mark r.2).1 = τ.paperTailSignature.1 := by
  have hh := PBP.last_signed ht hu w 0
  rw [ACResult.pre_zero] at hh
  intro r hr
  rw [hh,List.mem_singleton] at hr
  subst r
  exact (PBP.single_weights τ.isDescent_descended hu ht).1

theorem BDParam.strict_mark (t : BDParam (x :: y :: dp) b τ w)
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hne : y ≠ first dp) :
    ∀ r ∈ τ.cycle w, (mark r.2).1 = τ.paperTailSignature.1 := by
  have ht := bd_tail h t.paint
  have u := τ.isDescent_descended
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  by_cases hz : τ.descended.depth = 0
  · exact last_mark ht hz w
  rw [lemma_11_5_a hi hu ht u τ.descended.isDescent_descended (bd_nonzero h t) hz hne,
    PBP.standardCycle]
  exact fun _ hr ↦ by rw [ACResult.mark_family hr]

/-- The second and third positive rows agree. -/
def FirstTie (dp : DualPart) := ∃ x y rs, dp = x :: y :: y :: rs

theorem BDParam.plain_mark (t : BDParam dp b τ w)
    (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) (hno : ¬FirstTie dp) :
    ∀ r ∈ τ.cycle w, (mark r.2).1 = τ.paperTailSignature.1 := by
  by_cases hl : dp.length ≤ 1
  · have hb : b = true := by
      cases b with
      | true => rfl
      | false =>
        have hz := h.length_D rfl
        have hh : dp ≠ [] := hn.resolve_left (by decide)
        have := List.length_pos_iff.mpr hh
        omega
    subst b
    obtain ⟨_,ht,hu,_⟩ := b_one_data h hl t.paint
    exact last_mark ht hu w
  match dp with
  | [] | [_] => simp at hl
  | x :: y :: dp =>
    apply t.strict_mark h
    cases dp with
    | nil => exact h.tail.head_pos.ne'
    | cons z rs => exact fun e ↦ hno ⟨x,y,rs,by rw [first_cons] at e; rw [e]⟩

/-- In the split branch the middle lift is always nontrivial. -/
theorem BDParam.split (t : BDParam (x :: y :: y :: dp) b τ w)
    (h : OrbitInput (x :: y :: y :: dp) (bdLabel b)) (u : τ.IsDescent υ) (v : υ.IsDescent ρ) :
    let L := ρ.cycle w.descendCM
    (τ.cycle w).Perm (τ.plusCycle L ++ τ.minusCycle L) ∧
    L.truncPlus ≠ [] ∧ (L.truncMinus ≠ [] ∨ .s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols) := by
  dsimp only
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have ht := bd_tail h t.paint
  have hy : υ.depth ≠ 0 := by
    rw [Ne,depth_iff hi hu,bd_mid_type t h u]
    intro hz
    have := (bd_mid_zero h hz).2.2
    contradiction
  have hp := lemma_11_5_b hi hu ht u v (bd_nonzero h t) hy rfl
  dsimp only at hp
  rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic (ht.middle u).1] at hp
  have hs := t.double h u v
  have hw := hs.input (bd_rest h) (.inr (by simp))
  obtain ⟨z,hz⟩ := hw.tail.symbol
  have hb := prop_11_4_image hi hu ht u v rfl hz
  have hh := (prop_11_8 hw.orthogonal hw.valid hw.mem).2 z hw.tail hz
  exact ⟨hp,hh.1.mpr (by unfold PBP.BalancedImage at hb; grind),hb.imp hh.2.mpr And.right⟩

theorem BDParam.tie_both (t : BDParam (x :: y :: y :: dp) b τ w)
    (h : OrbitInput (x :: y :: y :: dp) (bdLabel b)) (hs : y < x) (he : τ.epsilon = 0) :
    ∃ r ∈ τ.cycle w, 0 < (mark r.2).1 ∧ 0 < (mark r.2).2 := by
  have u := τ.isDescent_descended
  have v := τ.descended.isDescent_descended
  have ht := bd_tail h t.paint
  have hx := (PBP.epsilon_zero_iff_paperTailSymbol_d ht).mp he
  obtain ⟨hp,hq,_⟩ := PBP.paperTail_bounds ht hx
  obtain ⟨ha,hb,hc⟩ := t.split h u v
  by_cases hz : 2 ≤ τ.paperTailSignature.2
  · obtain ⟨r,hr,hh⟩ := ACResult.mem_both (a := τ.paperTailSignature.1)
      (b := τ.paperTailSignature.2-1) (by omega) (by omega)
      (show ACResult.intermediate (τ.descended.descended.cycle w.descendCM).truncPlus τ 0 ≠ []
        by simp [ACResult.intermediate,hb])
    exact ⟨r,ha.mem_iff.mpr (List.mem_append_left _ (by rw [PBP.plusCycle,he]; exact hr)),hh⟩
  have hn : (τ.descended.descended.cycle w.descendCM).truncMinus ≠ [] := by
    refine hc.resolve_right fun hf ↦ hz ?_
    have hd : .d ∈ τ.paperTailSymbols := (PBP.d_mem_iff ht).mpr he
    have hw := ACResult.tail_second_weight τ.paperTailSymbols
    rw [ite_eq_left hd,ite_eq_left hf.symm] at hw
    exact hw
  have hh := τ.paperTailSignature_sum
  rw [(bd_step_numbers h t.paint u v).1] at hh
  have hl := (h.head_mod).trans (h.row_mod y (by simp)).symm
  obtain ⟨r,hr,hh'⟩ := ACResult.mem_both (a := τ.paperTailSignature.1-1)
    (b := τ.paperTailSignature.2) (by omega) (by omega)
    (show ACResult.intermediate (τ.descended.descended.cycle w.descendCM).truncMinus τ 0 ≠ []
      by simp [ACResult.intermediate,hn])
  exact ⟨r,ha.mem_iff.mpr (List.mem_append_right _ (by rw [PBP.minusCycle,he]; exact hr)),hh'⟩

theorem BDParam.both (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b))
    (hh : first dp.tail.tail < first dp) (he : (τ.cycle w).truncMinus ≠ []) :
    ∃ r ∈ τ.cycle w, 0 < (mark r.2).1 ∧ 0 < (mark r.2).2 := by
  have hn : dp ≠ [] := by rintro rfl; simp at hh
  have ht := t.input h (.inr hn)
  have ha := ht.minus_ne.mp he
  by_cases hs : FirstTie dp
  · obtain ⟨x,y,dp,rfl⟩ := hs
    exact t.tie_both h hh ha
  obtain ⟨r,hr,hq⟩ := (ACResult.truncMinus_ne_iff _).mp he
  have hx := (PBP.epsilon_zero_iff_paperTailSymbol_d ht.tail).mp ha
  have hp := (PBP.paperTail_bounds ht.tail hx).1
  exact ⟨r,hr,by rw [t.plain_mark h (.inr hn) hs r hr]; omega,hq⟩

end DualPart
