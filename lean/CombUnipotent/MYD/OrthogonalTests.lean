import CombUnipotent.MYD.CycleRecursion

/-!
# Propositions 11.7 and 11.8 on all good-parity orthogonal inputs

Use the actual double descent, including the two choices of the B label.
The nilpotent shape of every term determines which induction step applies.
-/

theorem ACResult.IsMultiplicityFree.perm {L R : ACResult} (hl : L.IsMultiplicityFree)
    (hp : L.Perm R) : R.IsMultiplicityFree :=
  ⟨fun z hz ↦ hl.1 z (hp.mem_iff.mpr hz),
    (hp.pairwise_iff (fun h ↦ Ne.symm h)).mp hl.2⟩

namespace PBP
variable {τ : PBP} {wp : PPSet} {x : DRCSymbol} {L : ACResult}

/-- Single statement including the empty D diagram. -/
def OrthogonalTests (τ : PBP) (wp : PPSet) : Prop :=
  τ.cycle wp ≠ [] ∧ ∀ x, τ.HasTail → τ.paperTailSymbol = some x → (τ.cycle wp).TailTests x

theorem OrthogonalTests.of_tail (ht : τ.HasTail)
    (hh : ∀ x, τ.paperTailSymbol = some x → (τ.cycle wp).TailTests x) :
    τ.OrthogonalTests wp := by
  obtain ⟨x,hx⟩ := ht.symbol
  exact ⟨(hh x hx).1,fun y _ ↦ hh y⟩

theorem OrthogonalTests.empty (he : τ.depth = 0) (wp : PPSet) :
    τ.OrthogonalTests wp := by
  refine ⟨?_,fun _ ht hx ↦ empty_tests he ht hx wp⟩
  rw [τ.cycle_empty wp he]
  cases τ.γ <;> decide

theorem standardCycle_tests (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    (hn : L ≠ []) (w : Fin 2) (n : ℕ) : (τ.standardCycle L w n).TailTests x := by
  apply ACResult.tailTests_standard ht hx
  simp [ACResult.intermediate,ACResult.pre,hn]

theorem splitCycle_tests (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    {y : DRCSymbol} (ih : L.TailTests y) (hi : τ.BalancedImage y) :
    ACResult.TailTests (τ.plusCycle L ++ τ.minusCycle L) x := by
  apply ACResult.tailTests_split ht hx
  · have hp := ih.2.1.mpr (by unfold BalancedImage at hi; grind)
    simp [ACResult.intermediate,hp]
  · rcases hi with e|⟨_,h⟩
    · left
      have hm := ih.2.2.mpr e
      simp [ACResult.intermediate,hm]
    · exact .inr h

end PBP

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {b : ℕ} {τ υ ρ : PBP} {wp : PPSet} {γ : RootType}

/-- Proposition 11.7 including the two summands of (11.12). -/
theorem prop_11_7_split (hi : OrbitInput (b :: dp) υ.γ)
    (hu : (υ,wp.descend τ.γ) ∈ extended (b :: dp) υ.γ)
    (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hn : τ.depth ≠ 0) (hn' : υ.depth ≠ 0) (he : b = first dp) :
    let L := ρ.cycle ((wp.descend τ.γ).descend υ.γ)
    (τ.cycle wp).IsMultiplicityFree ∧
      (τ.plusCycle L).IsMultiplicityFree ∧ (τ.minusCycle L).IsMultiplicityFree := by
  have hw := τ.cycle_multiplicity wp
  have hw' := hw.perm (lemma_11_5_b hi hu ht h k hn hn' he)
  exact ⟨hw,hw'.sublist (List.sublist_append_left _ _),hw'.sublist (List.sublist_append_right _ _)⟩

theorem orthogonal_tests {dp : DualPart} {τ : PBP} {wp : PPSet} (ho : PBP.IsB τ.γ ∨ τ.γ = .D)
    (hi : OrbitInput dp τ.γ) (hu : (τ,wp) ∈ extended dp τ.γ) : τ.OrthogonalTests wp := by
  by_cases hn : τ.depth = 0
  · exact .empty hn wp
  cases dp with
  | nil => exact (hn (empty_depth hi hu)).elim
  | cons a dp =>
    have ht := orthogonal_tail hi hu ho
    let υ := τ.descended
    have h : τ.IsDescent υ := τ.isDescent_descended
    obtain ⟨hi',hu'⟩ := descent_input hi hu h
    by_cases hn' : υ.depth = 0
    · exact .of_tail ht fun _ hx ↦ PBP.single_tests h hn hn' ht hx wp
    cases dp with
    | nil => exact (hn' (empty_depth hi' hu')).elim
    | cons b dp =>
      let ρ := υ.descended
      have k : υ.IsDescent ρ := υ.isDescent_descended
      obtain ⟨hi'',hu''⟩ := descent_input hi' hu' k
      have ih := orthogonal_tests (ht.inner_orthogonal h k) hi'' hu''
      refine .of_tail ht fun x hx ↦ ?_
      by_cases he : b = first dp
      · have ht' := (cm_tail hi' hu' (ht.middle h).1 k he).1
        obtain ⟨y,hy⟩ := ht'.symbol
        have hb := prop_11_4_image hi' hu' ht h k he hy
        exact (PBP.splitCycle_tests ht hx (ih.2 y ht' hy) hb).perm
          (lemma_11_5_b hi' hu' ht h k hn hn' he).symm
      · rw [lemma_11_5_a hi' hu' ht h k hn hn' he]
        exact PBP.standardCycle_tests ht hx ih.1 _ _
termination_by dp.length

/-- Proposition 11.8. No induction hypothesis, nonzero input, shape
comparison, first-entry or signature hypothesis is supplied by the caller. -/
theorem prop_11_8 (ho : PBP.IsB γ ∨ γ = .D)
    (hi : OrbitInput dp γ) (hu : (τ,wp) ∈ extended dp γ) :
    τ.cycle wp ≠ [] ∧
    ∀ x, τ.HasTail → τ.paperTailSymbol = some x →
      ((τ.cycle wp).truncPlus ≠ [] ↔ x ≠ .s) ∧
      ((τ.cycle wp).truncMinus ≠ [] ↔ x = .d) := by
  obtain rfl := ((mem_extended _ _ _ _).mp hu).2.1
  have hh := orthogonal_tests ho hi hu
  exact ⟨hh.1,fun x ht hx ↦ (hh.2 x ht hx).2⟩

end DualPart
