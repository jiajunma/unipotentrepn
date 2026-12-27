import CombUnipotent.MYD.QuasiCriterionCM

/-! # A converse to singleton support, and the exact maximum

In type B the quantifier ranges over both terminal labels. The maximum
is attained by a single special painting at every primitive selection.
-/

namespace DualPart
open BMSZ.Orbit PairSupport
open scoped Classical
variable {dp : DualPart} {γ δ : RootType} {τ : PBP} {w : PPSet}

/-- One factor of two per distinct length of a positive equal pair. -/
def maxCycleSize (dp : DualPart) (γ : RootType) : ℕ := 2 ^ (tieLengths dp γ).card

theorem maxCycleSize_of_ordinary (ho : ordinary γ = ordinary δ) (dp : DualPart) :
    maxCycleSize dp γ = maxCycleSize dp δ := by
  cases γ <;> cases δ <;> first | rfl | simp [ordinary] at ho

theorem maxCycleSize_eq_one (h : OrbitInput dp γ) :
    maxCycleSize dp γ = 1 ↔ Quasi dp γ := by
  rw [quasi_iff_tieLengths_empty h,← Finset.card_eq_zero,maxCycleSize]
  cases (tieLengths dp γ).card with
  | zero => simp
  | succ n => rw [pow_succ]; omega

private theorem find_bd (hn : ¬(γ = .C ∨ γ = .M)) :
    ∃ b, ordinary γ = ordinary (bdLabel b) := by
  cases γ <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | simp at hn

theorem cycle_size_le (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    (τ.cycle w).length ≤ maxCycleSize dp γ := by
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  by_cases hm : τ.γ = .C ∨ τ.γ = .M
  · simpa only [maxCycleSize,tieLengths,ite_eq_left hm,power] using cm_bound h hm ht
  · obtain ⟨b,hb⟩ := find_bd hm
    have t : BDParam dp b τ w :=
      ⟨mem_bdSpecial.mpr ⟨hb,special_of_extended ht⟩,
        by rw [← selections_of_ordinary hb]; exact (extended_iff.mp ht).2⟩
    simpa only [maxCycleSize,tieLengths,ite_eq_right hm,power] using
      (bd_bound (h.of_ordinary hb) t).1

/-- A single special painting attains the sharp upper bound at every
selection of primitive pairs, even when the selection is empty. -/
theorem cycle_size_attained (h : OrbitInput dp γ) :
    ∃ τ : PBP, ordinary τ.γ = ordinary γ ∧ Special dp τ ∧
      ∀ w ∈ selections dp γ, (τ.cycle w).length = maxCycleSize dp γ := by
  by_cases hm : γ = .C ∨ γ = .M
  · obtain ⟨τ,ht,hp⟩ := cm_peak h hm
    have hg := ((mem_atSelection _ _ _ _).mp ht).1
    refine ⟨τ,congrArg ordinary hg,?_,?_⟩
    · rw [← hg] at ht; exact ht
    · simpa only [maxCycleSize,tieLengths,ite_eq_left hm,power] using hp
  · obtain ⟨b,hb⟩ := find_bd hm
    obtain ⟨τ,ht,_,hp⟩ := bd_peak (h.of_ordinary hb)
    obtain ⟨ho,hs⟩ := mem_bdSpecial.mp ht
    refine ⟨τ,ho.trans hb.symm,hs,fun w hw ↦ ?_⟩
    rw [selections_of_ordinary hb] at hw
    simpa only [maxCycleSize,tieLengths,ite_eq_right hm,power] using (hp w hw).1

/-- It suffices to test the empty primitive selection on all special paintings. -/
theorem quasi_iff_empty_singleton (h : OrbitInput dp γ) :
    Quasi dp γ ↔ ∀ τ : PBP, ordinary τ.γ = ordinary γ → Special dp τ →
      (τ.cycle ∅).length = 1 := by
  constructor
  · intro hq τ ho ht
    obtain ⟨_,he,_⟩ := (hq.of_ordinary ho.symm).singleton
      (h.of_ordinary ho.symm) ht.extended_empty
    rw [he]; rfl
  · intro hs
    obtain ⟨τ,ho,ht,hp⟩ := cycle_size_attained h
    rw [← maxCycleSize_eq_one h,← hp ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    exact hs τ ho ht

/-- The universal singleton assertion characterizes quasi-distinguished
partitions. The mark has coefficient one and the prescribed BV shape. -/
theorem quasi_iff_singleton (h : OrbitInput dp γ) :
    Quasi dp γ ↔ ∀ (τ : PBP) (w : PPSet), ordinary τ.γ = ordinary γ →
      (τ,w) ∈ extended dp τ.γ → ∃ E, τ.cycle w = [(1,E)] ∧ IsDiagram dp γ E := by
  constructor
  · intro hq τ w ho ht
    obtain ⟨E,he,hd⟩ := (hq.of_ordinary ho.symm).singleton (h.of_ordinary ho.symm) ht
    exact ⟨E,he,hd.of_ordinary ho⟩
  · intro hs
    apply (quasi_iff_empty_singleton h).mpr
    intro τ ho ht
    obtain ⟨_,he,_⟩ := hs τ ∅ ho ht.extended_empty
    rw [he]; rfl

/-- Equivalently every actual cycle has exactly one underlying signed orbit. -/
theorem quasi_iff_signed_singleton (h : OrbitInput dp γ) :
    Quasi dp γ ↔ ∀ (τ : PBP) (w : PPSet), ordinary τ.γ = ordinary γ →
      (τ,w) ∈ extended dp τ.γ →
        ((τ.cycle w).realize.support.image ILS.MarkedPoint.forget).card = 1 := by
  constructor
  · intro hq τ w ho ht
    obtain ⟨_,he,_⟩ := (quasi_iff_singleton h).mp hq τ w ho ht
    rw [ACResult.signed_card_eq_length (τ.cycle_multiplicity w),he]; rfl
  · intro hs
    apply (quasi_iff_empty_singleton h).mpr
    intro τ ho ht
    rw [← ACResult.signed_card_eq_length (τ.cycle_multiplicity ∅)]
    exact hs τ ∅ ho ht.extended_empty

end DualPart
