import CombUnipotent.MYD.CMQuasi

/-! # The full descent image in Proposition 11.16

At a vacant first pair the type is metaplectic. The two descended
labels are still distinct even though both paintings have no cells.
-/

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {γ : RootType} {τ ρ : PBP}

/-- At zero depth nextType selects the positive B label. -/
theorem empty_M_label (ht : τ.depth = 0) (hg : τ.γ = .M) (k : τ.IsDescent ρ) :
    ρ.γ = .Bplus := by
  rw [k.label,PBP.nextType,dite_eq_left hg,PBP.descentType_M,ite_eq_right]
  rintro ⟨z,hz⟩
  have hh := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hz).1
  rw [(τ.depth_zero.mp ht).1] at hh
  exact YoungDiagram.notMem_bot _ hh

theorem special_nil (τ : PBP) : Special [] τ ↔ τ.depth = 0 := by
  rw [Special,mem_atSelection,τ.depth_zero]
  cases h : τ.γ <;> simp only [shapes,regular,List.mergeSort_eq_insertionSort,true_and]
  all_goals rfl

/-- The empty M fibre also has the non-s image criterion. -/
theorem prop_11_16_empty (ht : Special [] ρ) (hb : PBP.IsB ρ.γ) :
    (∃! τ : PBP, τ ∈ atSelection [] .M ∅ ∧ τ.IsDescent ρ) ↔
      ρ.paperTailSymbol ≠ some .s := by
  have hn := (special_nil _).mp ht
  rw [PBP.empty_tail_B hn hb]
  constructor
  · rintro ⟨τ,⟨ha,hk⟩,_⟩
    have hg := ((mem_atSelection _ _ _ _).mp ha).1
    have hd : τ.depth = 0 := (special_nil _).mp (by unfold Special; rwa [hg])
    rw [ite_eq_left (empty_M_label hd hg hk)]
    decide
  · intro hc
    have hg : ρ.γ = .Bplus := by by_contra he; exact hc (by rw [ite_eq_right he])
    have hm := (extended_iff.mp zeroM_mem).1
    have hd : zeroM.depth = 0 := zeroM.depth_zero.mpr ⟨rfl,rfl⟩
    have hk := zeroM.isDescent_descended
    have he := PBP.empty_eq (hk.empty hd) hn ((empty_M_label hd rfl hk).trans hg.symm)
    have hu : zeroM.IsDescent ρ := he ▸ hk
    exact ⟨_,⟨hm,hu⟩,fun _ hh ↦ cm_injective (.inr rfl) hh.1 hm hh.2 hu⟩

/-- Proposition 11.16, with both rows understood to be zero if absent. -/
theorem prop_11_16_total (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : Special dp.tail ρ) (hl : γ.IsLiftFrom ρ.γ) :
    (∃! τ : PBP, τ ∈ atSelection dp γ ∅ ∧ τ.IsDescent ρ) ↔
      (first dp = second dp → ρ.paperTailSymbol ≠ some .s) := by
  cases dp with
  | cons b dp =>
    rw [first_cons,← first_tail,List.tail_cons]
    exact prop_11_16 h hm ht hl
  | nil =>
    rcases hm with rfl|rfl
    · have := h.length_C rfl; simp at this
    have hb : PBP.IsB ρ.γ := by
      cases e : ρ.γ <;> simp [RootType.IsLiftFrom,e,RootType.dualDescent,PBP.IsB] at hl ⊢
    simpa only [show first [] = second [] from rfl,true_implies] using prop_11_16_empty ht hb

/-- The two labels in the metaplectic target are kept in the same set. -/
def cmDescentImage (dp : DualPart) (γ : RootType) : Set PBP :=
  {ρ | Special dp.tail ρ ∧ γ.IsLiftFrom ρ.γ ∧
    (first dp = second dp → ρ.paperTailSymbol ≠ some .s)}

/-- Proposition 11.16 as a bijection onto its stated image. -/
theorem prop_11_16_bijOn (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M) :
    Set.BijOn PBP.descended {τ | τ ∈ atSelection dp γ ∅} (cmDescentImage dp γ) := by
  refine ⟨?_,?_,?_⟩
  · intro τ ht
    change τ ∈ atSelection dp γ ∅ at ht
    have hg := ((mem_atSelection _ _ _ _).mp ht).1
    have hu : Special dp τ := by unfold Special; rwa [hg]
    have hk := τ.isDescent_descended
    have hl : γ.IsLiftFrom τ.descended.γ := by rw [← hg,hk.label]; exact τ.isLiftFrom_nextType
    have hs : Special dp.tail τ.descended := by
      cases dp with
      | nil => exact (special_nil _).mpr (hk.empty ((special_nil _).mp hu))
      | cons b dp => exact hu.descend (hg.symm ▸ h) hk
    refine ⟨hs,hl,(prop_11_16_total h hm hs hl).mp ?_⟩
    exact ⟨_,⟨ht,hk⟩,fun _ hh ↦ cm_injective hm hh.1 ht hh.2 hk⟩
  · intro τ ht σ hs he
    exact cm_injective hm ht hs τ.isDescent_descended (he.symm ▸ σ.isDescent_descended)
  · rintro ρ ⟨hs,hl,ha⟩
    obtain ⟨τ,⟨ht,hk⟩,_⟩ := (prop_11_16_total h hm hs hl).mpr ha
    exact ⟨τ,ht,τ.isDescent_descended.unique hk⟩

end DualPart
