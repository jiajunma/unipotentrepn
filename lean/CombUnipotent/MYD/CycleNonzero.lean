import CombUnipotent.MYD.CMLift

/-! # Nonvanishing for all ordinary inputs

The balanced case in Proposition 11.17(a) uses Proposition 11.8 with
the actual tail symbol of the descended painting.
-/

namespace DualPart
open BMSZ.Orbit

variable {dp : DualPart} {b : ℕ} {τ υ ρ : PBP} {wp : PPSet} {γ : RootType}

/-- The necessary condition of (11.23)(b). -/
theorem prop_11_16_image (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (he : b = first dp) :
    ∃ y, ρ.HasTail ∧ ρ.paperTailSymbol = some y ∧ y ≠ .s := by
  have hh := (cm_tail h ht hm k he).1
  obtain ⟨y,hy⟩ := hh.symbol
  refine ⟨y,hh,hy,?_⟩
  obtain ⟨hc,hb⟩ := cm_tie_shape h ht he
  rcases hm with e|e
  · exact PBP.balanced_symbol_C e k (hc e) hh hy
  · exact PBP.balanced_symbol_M e k (hb e).1 (hb e).2 hh hy

theorem cm_tie_plus (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (he : b = first dp) :
    (ρ.cycle (wp.descend υ.γ)).truncPlus ≠ [] := by
  obtain ⟨hi,hρ⟩ := descent_input h ht k
  obtain ⟨y,hh,hy,hn⟩ := prop_11_16_image h ht hm k he
  exact ((prop_11_8 (cm_source_orthogonal hm k) hi hρ).2 y hh hy).1.mpr hn

theorem cm_cycle_nonzero (h : OrbitInput dp υ.γ)
    (ht : (υ,wp) ∈ extended dp υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M) :
    υ.cycle wp ≠ [] := by
  by_cases hn : υ.depth = 0
  · rw [υ.cycle_empty wp hn]
    cases υ.γ <;> decide
  cases dp with
  | nil => exact (hn (empty_depth h ht)).elim
  | cons b dp =>
    let ρ := υ.descended
    have k : υ.IsDescent ρ := υ.isDescent_descended
    obtain ⟨hi,hρ⟩ := descent_input h ht k
    by_cases he : b = first dp
    · have hp := cm_tie_plus h ht hm k he
      have hl := (cm_split h ht hm k hn he).length_eq
      intro hz
      simp [hz,ACResult.cmAugment] at hl
      have := List.length_pos_iff.mpr hp
      omega
    · have hh := (prop_11_8 (cm_source_orthogonal hm k) hi hρ).1
      rw [cm_standard h ht hm k hn he,ACResult.cmAugment_ne]
      simp [ACResult.pre,hh]

/-- The complete output on a good-parity orbit is nonempty and
multiplicity free. It also includes Proposition 11.17(a). -/
theorem cycle_nonzero (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ) :
    τ.cycle wp ≠ [] ∧ (τ.cycle wp).IsMultiplicityFree := by
  refine ⟨?_,τ.cycle_multiplicity wp⟩
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  by_cases hm : τ.γ = .C ∨ τ.γ = .M
  · exact cm_cycle_nonzero h ht hm
  · exact (prop_11_8 (by cases e : τ.γ <;> simp [PBP.IsB,e] at hm ⊢) h ht).1

theorem computeAll_nonzero (h : OrbitInput dp γ) {a : Option ACResult}
    (ha : (τ,wp,a) ∈ computeAll dp γ) :
    ∃ L, a = some L ∧ L ≠ [] ∧ L.IsMultiplicityFree ∧
      ∀ z ∈ L, ILS.ValidFor z.2 γ ∧
        SYD.HasShape (ILS.unmark z.2) (bvCols dp γ) := by
  obtain ⟨ht,hc⟩ := (mem_computeAll _ _ _ _ _).mp ha
  obtain ⟨hn,hm⟩ := cycle_nonzero h ht
  refine ⟨τ.cycle wp, ?_,hn,hm,fun z hz ↦ ?_⟩
  · exact hc.symm.trans (τ.computeAC_eq wp)
  · obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
    exact ⟨(τ.cycle_valid_sign wp z hz).1,computeAC_shape h ht (τ.computeAC_eq wp) z hz⟩

end DualPart
