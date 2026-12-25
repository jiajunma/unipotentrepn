import CombUnipotent.MYD.DInverse

/-! # The boundary of a B painting

The tail multiset recovers the extra letter. Together with the inner
label this also determines the outer label, even if the two paintings
were originally presented with different B labels. -/

namespace PBP
variable {τ σ υ ν ρ : PBP}

theorem extraB_mem (hg : IsB τ.γ) : τ.tailExtraB ∈ τ.paperTailSymbols := by
  rw [full_B hg]; exact List.mem_cons_self

theorem extraB_c (hg : IsB τ.γ) : .c ∈ τ.paperTailSymbols ↔ τ.tailExtraB = .c := by
  rw [full_B hg,List.mem_cons,or_iff_left (excessB_no_c hg),eq_comm]

theorem extraB_min (hg : IsB τ.γ) (hn : τ.tailExtraB ≠ .c)
    {x : DRCSymbol} (hx : x ∈ τ.paperTailSymbols) :
    τ.tailExtraB.layerOrd ≤ x.layerOrd := by
  have hnd : x ≠ .dot := fun he ↦ τ.paperTail_no_dot (he ▸ hx)
  rw [full_B hg,List.mem_cons] at hx
  rcases hx with rfl|hx
  · exact le_rfl
  obtain ⟨j,hj,hj',rfl⟩ := excessB_mem.mp hx
  have hs : DRCSymbol.s.layerOrd ≤ (τ.Q.paint j 0).layerOrd := by
    revert hnd
    cases τ.Q.paint j 0 <;> decide
  have hm := τ.mono_Q (τ.P.shape.colLen 0 - 1) 0 j 0 (by omega) le_rfl
    (YoungDiagram.mem_iff_lt_colLen.mpr hj')
  dsimp only [tailExtraB] at hn ⊢
  split_ifs at hn ⊢ <;> first | contradiction | exact hs | exact hm

theorem extraB_eq (hg : IsB τ.γ) (hg' : IsB σ.γ)
    (he : τ.paperTailSymbols.Perm σ.paperTailSymbols) : τ.tailExtraB = σ.tailExtraB := by
  have hc : τ.tailExtraB = .c ↔ σ.tailExtraB = .c := by
    rw [← extraB_c hg,← extraB_c hg',he.mem_iff]
  by_cases h : τ.tailExtraB = .c
  · exact h.trans (hc.mp h).symm
  exact DRCSymbol.eq_of_layerOrd_eq (le_antisymm
    (extraB_min hg h (he.mem_iff.mpr (extraB_mem hg')))
    (extraB_min hg' (mt hc.mpr h) (he.mem_iff.mp (extraB_mem hg))))

theorem boundary_no_c (hg : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.boundary ≠ .c := by
  unfold boundary
  split
  · decide
  · exact τ.Q_col0_no_c_of_B hg (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))

theorem extraB_boundary (τ : PBP) :
    τ.tailExtraB = if τ.boundary = .dot ∨ τ.boundary = .s then
      if τ.γ = .Bplus then .c else .s
    else τ.boundary := by
  dsimp only [tailExtraB,boundary]
  by_cases hz : τ.P.shape.colLen 0 = 0 <;> simp [hz]

/-- The inverse table follows from the contribution of the boundary
to the signature, with the fictitious dot for a missing left column. -/
theorem boundary_recover (hg : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    τ.boundary = (if τ.tailExtraB = .c ∨ τ.tailExtraB = .s then
        if ρ.γ = .Bplus then .dot else .s
      else τ.tailExtraB) ∧
    τ.γ = (if τ.tailExtraB = .c then .Bplus else if τ.tailExtraB = .s then .Bminus else ρ.γ) := by
  have he := tag_boundary hg h k hl
  have hi := (twoShapesB hg h k).2.1
  have hn := boundary_no_c hg hl
  rw [extraB_boundary] at he ⊢
  rcases hg with h₁|h₁ <;> rcases hi with h₂|h₂ <;>
    cases hx : τ.boundary <;> simp [hx,h₁,h₂,tag,DRCSymbol.tailContrib,Prod.ext_iff] at hn he ⊢

theorem first_Q_eq (hg : IsB τ.γ) (hg' : IsB σ.γ)
    (hp : τ.P.shape = σ.P.shape) (hq : τ.Q.shape = σ.Q.shape)
    (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0)
    (hb : τ.boundary = σ.boundary) (he : τ.excessB.Perm σ.excessB)
    {i : ℕ} (hi : i < τ.Q.shape.colLen 0) : τ.Q.paint i 0 = σ.Q.paint i 0 := by
  by_cases hm : i < τ.P.shape.colLen 0
  · by_cases ht : i+1 < τ.P.shape.colLen 0
    · have hu : i+1 < σ.P.shape.colLen 0 := hp ▸ ht
      have ha := ((τ.dot_match i 0).mp
        ⟨YoungDiagram.mem_iff_lt_colLen.mpr hm,upper_dot_B hg ht⟩).2
      have hc := ((σ.dot_match i 0).mp
        ⟨YoungDiagram.mem_iff_lt_colLen.mpr (hp ▸ hm),upper_dot_B hg' hu⟩).2
      exact ha.trans hc.symm
    · simpa [boundary,← hp,show τ.P.shape.colLen 0 = i + 1 by omega] using hb
  apply PaintedYoungDiagram.col0_eq τ.mono_Q σ.mono_Q hq hl _ (le_of_not_gt hm) hi
  intro x
  simpa only [count_excessB,tailLen_B,hp,hq] using he.count_eq x

theorem double_injective_B (hg : IsB τ.γ) (hg' : IsB σ.γ)
    (hp : τ.P.shape = σ.P.shape) (hq : τ.Q.shape = σ.Q.shape)
    (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (h' : σ.IsDescent ν) (k' : ν.IsDescent ρ)
    (he : τ.paperTailSymbols.Perm σ.paperTailSymbols) : τ = σ := by
  have hl' : σ.P.shape.colLen 0 ≤ σ.Q.shape.colLen 0 := by rwa [← hp,← hq]
  have hx := extraB_eq hg hg' he
  obtain ⟨ha,hb⟩ := boundary_recover hg hl h k
  rw [hx] at ha hb
  obtain ⟨ha',hb'⟩ := boundary_recover hg' hl' h' k'
  rw [full_B hg,full_B hg',hx] at he
  have hc := @first_Q_eq τ σ hg hg' hp hq hl (ha.trans ha'.symm) he.cons_inv
  obtain ⟨hP,hQ⟩ := twoStep_paint_B hg h k
  obtain ⟨hP',hQ'⟩ := twoStep_paint_B hg' h' k'
  obtain ⟨_,_,_,_,hρ,hρ'⟩ := twoShapesB hg h k
  refine ext'' (hb.trans hb'.symm) (PaintedYoungDiagram.eq_on hp ?_)
    (PaintedYoungDiagram.eq_on hq ?_)
  · intro i j hm
    cases j with
    | succ j =>
      have hu : (i,j) ∈ ρ.P.shape := hρ.symm ▸ YoungDiagram.mem_shiftLeft.mpr hm
      exact (hP i j hu).symm.trans (hP' i j hu)
    | zero =>
      have hm' : (i,0) ∈ σ.P.shape := hp ▸ hm
      have heq := hc ((YoungDiagram.mem_iff_lt_colLen.mp hm).trans_le hl)
      have hd : τ.P.paint i 0 = .dot ↔ σ.P.paint i 0 = .dot := by
        constructor
        · intro e
          obtain ⟨hmq,hd⟩ := (τ.dot_match i 0).mp ⟨hm,e⟩
          exact ((σ.dot_match i 0).mpr ⟨hq ▸ hmq,heq.symm.trans hd⟩).2
        · intro e
          obtain ⟨hmq,hd⟩ := (σ.dot_match i 0).mp ⟨hm',e⟩
          exact ((τ.dot_match i 0).mpr ⟨hq.symm ▸ hmq,heq.trans hd⟩).2
      by_cases hd' : τ.P.paint i 0 = .dot
      · exact hd'.trans (hd.mp hd').symm
      exact (τ.P_nonDot_eq_c_of_B hg _ _ hm hd').trans
        (σ.P_nonDot_eq_c_of_B hg' _ _ hm' (mt hd.mpr hd')).symm
  · intro i j hm
    cases j with
    | succ j =>
      have hu : (i,j) ∈ ρ.Q.shape := hρ'.symm ▸ YoungDiagram.mem_shiftLeft.mpr hm
      exact (hQ i j hu).symm.trans (hQ' i j hu)
    | zero => exact hc (YoungDiagram.mem_iff_lt_colLen.mp hm)

end PBP
