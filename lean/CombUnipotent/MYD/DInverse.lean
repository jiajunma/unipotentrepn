import CombUnipotent.MYD.TailCounts

/-! # Injectivity of the corrected double descent in type D -/

/-- Compare paint functions on the common diagram. -/
theorem PaintedYoungDiagram.eq_on {P Q : PaintedYoungDiagram} (h : P.shape = Q.shape)
    (he : ∀ i j, (i,j) ∈ P.shape → P.paint i j = Q.paint i j) : P = Q := by
  apply PaintedYoungDiagram.ext' h
  funext i j
  by_cases hm : (i,j) ∈ P.shape
  · exact he i j hm
  · rw [P.paint_outside i j hm,Q.paint_outside i j (h ▸ hm)]

/-- The original first column is already in layer order. -/
theorem PaintedYoungDiagram.col0_eq {P Q : PaintedYoungDiagram}
    (hP : P.layerMonotone) (hQ : Q.layerMonotone) (h : P.shape = Q.shape)
    {a : ℕ} (ha : a ≤ P.shape.colLen 0)
    (he : ∀ x, PBP.countCol0 P.paint x a (P.shape.colLen 0 - a) =
      PBP.countCol0 Q.paint x a (P.shape.colLen 0 - a)) {i : ℕ}
    (hi : a ≤ i) (hi' : i < P.shape.colLen 0) : P.paint i 0 = Q.paint i 0 := by
  have hu := PBP.monotone_col_unique _ _ _ _ (P.shape.colLen 0) (Nat.add_sub_of_le ha).le
    (fun i j h k ↦ hP i 0 j 0 h le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr k))
    (fun i j l k ↦ hQ i 0 j 0 l le_rfl (h ▸ YoungDiagram.mem_iff_lt_colLen.mpr k)) he
    (i-a) (by omega)
  rwa [Nat.add_sub_of_le hi] at hu

namespace PBP
variable {τ σ υ ν ρ : PBP}

/-- Recover the change of color from the double descent and the tail. -/
theorem correctD_recover (hg : τ.γ = .D) (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    τ.correctD ↔ τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 ∧
      ρ.P.paint (τ.Q.shape.colLen 0) 0 = .r ∧ .s ∉ τ.paperTailSymbols := by
  let i := τ.Q.shape.colLen 0
  have hp := (twoShapes hg h k).2.2.2.2.1
  have hr (hm : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1) :
      ρ.P.paint i 0 = if τ.correctD then .r else τ.P.paint i 1 := by
    have hρ : (i,0) ∈ ρ.P.shape := by
      rw [hp,YoungDiagram.mem_shiftLeft,YoungDiagram.mem_iff_lt_colLen]
      exact hm.symm ▸ Nat.lt_succ_self _
    simpa only [i,and_true] using twoStep_paint_D hg h k hρ
  rw [full_D_mem hg (by decide) (by decide)]
  constructor
  · intro hc
    obtain ⟨hm,_,ha⟩ := (correctD_interval τ).mp hc
    refine ⟨hm,(hr hm).trans (ite_eq_left hc),?_⟩
    intro hs
    obtain ⟨j,hj,hj',he⟩ := excessD_mem.mp hs
    have := ha _ hj' hj
    simp [he] at this
  · rintro ⟨hm,hρ,hs⟩
    by_contra hc
    have he : τ.P.paint i 1 = .r := ((hr hm).trans (ite_eq_right hc)).symm.trans hρ
    have hi : i < τ.P.shape.colLen 1 := by unfold i; omega
    have hi' := hi.trans_le (τ.P.shape.colLen_anti 0 1 (by decide))
    have hn : τ.P.paint i 0 ≠ .dot := τ.col0_nonDot_tail_D hg le_rfl hi'
    have hns : τ.P.paint i 0 ≠ .s := fun e ↦ hs (excessD_mem.mpr ⟨i,le_rfl,hi',e⟩)
    have hnr : τ.P.paint i 0 ≠ .r := fun e ↦ Nat.zero_ne_one (τ.row_r i .L .L 0 1 e he).2
    have hl := τ.mono_P i 0 i 1 le_rfl (by decide) (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    rw [he] at hl
    revert hn hns hnr hl
    cases τ.P.paint i 0 <;> decide

theorem excessD_of_correct (hc : τ.correctD) : τ.excessD = .r :: τ.excessD.tail := by
  have hm : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 := hc.1
  have hr := hc.2.1
  rw [hm,Nat.add_sub_cancel] at hr
  have hle := τ.P.shape.colLen_anti 0 1 (by decide)
  have ht : τ.tailLen_D = τ.tailLen_D - 1 + 1 := by unfold tailLen_D; omega
  rw [excessD,ht,List.range_succ_eq_map,List.map_cons,Nat.add_zero,hr]
  rfl

theorem excessD_perm (hg : τ.γ = .D) (hg' : σ.γ = .D) (hc : τ.correctD ↔ σ.correctD)
    (he : τ.paperTailSymbols.Perm σ.paperTailSymbols) : τ.excessD.Perm σ.excessD := by
  simp only [paperTailSymbols,hg,hg',hc] at he
  by_cases h : σ.correctD
  · simp only [ite_eq_left h] at he
    rw [excessD_of_correct (hc.mpr h),excessD_of_correct h]
    exact he.cons_inv.cons _
  · simpa only [ite_eq_right h] using he

theorem double_injective_D (hg : τ.γ = .D) (hg' : σ.γ = .D)
    (hp : τ.P.shape = σ.P.shape) (hq : τ.Q.shape = σ.Q.shape)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (h' : σ.IsDescent ν) (k' : ν.IsDescent ρ)
    (he : τ.paperTailSymbols.Perm σ.paperTailSymbols) : τ = σ := by
  have hc : τ.correctD ↔ σ.correctD := by
    rw [correctD_recover hg h k,correctD_recover hg' h' k',hp,hq,he.mem_iff]
  have hr := (twoShapes hg h k).2.2.2.2.1
  have hd {t : PBP} (ht : t.γ = .D) {i j : ℕ} (hm : (i,j) ∈ t.Q.shape) :
      t.Q.paint i j = .dot := by simpa only [ht,DRCSymbol.allowed] using t.sym_Q _ _ hm
  refine ext'' (hg.trans hg'.symm) (PaintedYoungDiagram.eq_on hp ?_)
    (PaintedYoungDiagram.eq_on hq fun i j hm ↦ (hd hg hm).trans (hd hg' (hq ▸ hm)).symm)
  intro i j hm
  cases j with
  | zero =>
    by_cases hi : i < τ.Q.shape.colLen 0
    · have hq₁ := YoungDiagram.mem_iff_lt_colLen.mpr hi
      have hq₂ : (i,0) ∈ σ.Q.shape := hq ▸ hq₁
      exact ((τ.dot_match i 0).mpr ⟨hq₁,hd hg hq₁⟩).2.trans
        ((σ.dot_match i 0).mpr ⟨hq₂,hd hg' hq₂⟩).2.symm
    apply PaintedYoungDiagram.col0_eq τ.mono_P σ.mono_P hp (τ.Q_colLen0_le_P_colLen0_D hg) _
      (le_of_not_gt hi) (YoungDiagram.mem_iff_lt_colLen.mp hm)
    intro x
    have := (excessD_perm hg hg' hc he).count_eq x
    simpa only [count_excessD,tailLen_D,hp,hq] using this
  | succ j =>
    have hm' : (i,j) ∈ ρ.P.shape := hr.symm ▸ YoungDiagram.mem_shiftLeft.mpr hm
    have ha := (twoStep_paint_D hg h k hm').symm.trans (twoStep_paint_D hg' h' k' hm')
    by_cases hh : τ.correctD ∧ (i,j) = (τ.Q.shape.colLen 0,0)
    · obtain ⟨hh,heq⟩ := hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      have e := ((correctD_interval τ).mp hh).2.1
      have e' := ((correctD_interval σ).mp (hc.mp hh)).2.1
      rw [e,hq,e']
    · have hs : ¬(σ.correctD ∧ (i,j) = (σ.Q.shape.colLen 0,0)) := by rwa [← hc,← hq]
      simpa only [ite_eq_right hh,ite_eq_right hs] using ha

end PBP
