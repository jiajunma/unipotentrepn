import CombUnipotent.MYD.QuasiCriterionBD

/-! # The sharp cycle size bound in types C and M -/

namespace DualPart.PairSupport
open BMSZ.Orbit SignatureCounts ACResult
variable {dp : DualPart} {x : ℕ} {γ : RootType} {τ ρ : PBP} {w : PPSet}

private theorem empty_length (h : OrbitInput [] γ) (ht : (τ,w) ∈ extended [] γ) :
    (τ.cycle w).length = 1 := by
  rw [τ.cycle_empty w (empty_depth h ht)]
  cases τ.γ <;> rfl

/-- The first pair contributes precisely the inner cut count in the
balanced case. The strict case includes the zero-dimensional C lift. -/
theorem cm_step (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (x :: dp) γ) (u : τ.IsDescent ρ) :
    let L := ρ.cycle (w.descend γ)
    (τ.cycle w).length = if x = first dp then L.cutCount else L.length := by
  dsimp only
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  by_cases hz : τ.depth = 0
  · have he := (depth_iff h ht).mp hz
    have hp := h.head_pos
    obtain rfl : dp = [] := by
      cases dp with
      | nil => rfl
      | cons y dp =>
        have hy := h.tail.head_pos
        rcases hm with hg|hg <;> simp [hg,orbitDim,oddDimension] at he <;> omega
    obtain ⟨hi,hu⟩ := descent_input h ht u
    rw [ite_eq_right (show x ≠ first [] from hp.ne'),empty_length hi hu,τ.cycle_empty w hz]
    cases τ.γ <;> rfl
  by_cases he : x = first dp
  · rw [ite_eq_left he,(cm_split h ht hm u hz he).length_eq]
    simp [cmAugment,cutCount]
  · rw [ite_eq_right he,cm_standard h ht hm u hz he]
    simp [cmAugment,pre]

theorem cm_bound (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended dp γ) : (τ.cycle w).length ≤ power dp := by
  cases dp with
  | nil => simp [empty_length h ht,power,ties]
  | cons x dp =>
    have hh := h.tail
    rw [cm_bd_eq hm] at hh
    obtain ⟨hl,hc⟩ := bd_bound hh (cm_bd_param h hm ht τ.isDescent_descended)
    rw [cm_step h hm ht τ.isDescent_descended,power_step h]
    split
    · exact hc
    · exact hl

/-- The same special painting attains the maximum at every primitive
selection, including the empty one. -/
theorem cm_peak (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M) :
    ∃ τ ∈ atSelection dp γ ∅, ∀ w ∈ selections dp γ, (τ.cycle w).length = power dp := by
  cases dp with
  | nil =>
    obtain rfl : γ = .M := hm.resolve_left (fun he ↦ by have := h.length_C he; simp at this)
    have ht := (extended_iff.mp zeroM_mem).1
    refine ⟨_,ht,fun w hw ↦ ?_⟩
    rw [empty_length h (extended_iff.mpr ⟨ht,hw⟩)]
    simp [power,ties]
  | cons x dp =>
    have hh := h.tail
    rw [cm_bd_eq hm] at hh
    obtain ⟨ρ,hr,hd,ih⟩ := bd_peak hh
    obtain ⟨ho,hs⟩ := mem_bdSpecial.mp hr
    have hl : γ.IsLiftFrom ρ.γ := by
      rw [← cm_bd_eq hm] at ho
      rcases hm with rfl|rfl <;> cases ha : ρ.γ <;>
        simp [RootType.IsLiftFrom,RootType.dualDescent,ha,ordinary] at ho ⊢
    have hn : x = first dp → dp ≠ [] := by
      rintro he rfl
      exact h.head_pos.ne' he
    have hi : x = first dp → ρ.paperTailSymbol ≠ some .s := by
      intro he ht
      have := hd (hn he)
      simp [tailClass,ht] at this
    obtain ⟨τ,⟨ht,u⟩,_⟩ := (prop_11_16 h hm hs hl).mpr hi
    refine ⟨τ,ht,fun w hw ↦ ?_⟩
    have ha := extended_iff.mpr ⟨ht,hw⟩
    obtain ⟨hl,hc⟩ := ih _ (cm_bd_param h hm ha u).choice
    rw [cm_step h hm ha u,power_step h]
    split
    · exact hc (hn (by assumption))
    · exact hl

end DualPart.PairSupport
