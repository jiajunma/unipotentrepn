import CombUnipotent.MYD.ChoiceFlip
import CombUnipotent.MYD.Quasi

/-!
# A single primitive choice on the complete ordered cycle

For the pair of dual rows (a,a+1), insertion changes the signs
at lengths a+1, a+3, ... . Earlier rows, coefficients and the
order of terms are unchanged.
-/

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {γ δ : RootType} {τ : PBP} {w : PPSet} {j : ℕ}

theorem selection_subset (ht : (τ,w) ∈ extended dp γ) :
    w ⊆ primitivePairs dp γ :=
  Finset.mem_powerset.mp ((mem_selections _ _ _).mpr ((mem_extended _ _ _ _).mp ht).1)

theorem selection_change (ht : (τ,w) ∈ extended dp γ) {u : PPSet}
    (hu : u ⊆ primitivePairs dp γ) : (τ,u) ∈ extended dp γ :=
  (mem_extended _ _ _ _).mpr ⟨(mem_selections _ _ _).mp (Finset.mem_powerset.mpr hu),
    ((mem_extended _ _ _ _).mp ht).2⟩

theorem pairStart_pos (γ : RootType) (j : ℕ) : 0 < γ.pairStart j := by
  cases γ <;> simp [RootType.pairStart]

private theorem lifting_index (hl : γ.IsLiftFrom δ) (hn : j ∉ w)
    (hlate : ¬ ((γ = .C ∨ γ = .M) ∧ j = 0)) :
    ∃ i : ℕ, i ∉ w.descend γ ∧
      (PPSet.descend (insert j w) γ = insert i (w.descend γ)) ∧
      γ.pairStart j = δ.pairStart i + 1 ∧
      (if γ = .C ∨ γ = .M then PPSet.epsilon (insert j w) else 0) =
        (if γ = .C ∨ γ = .M then w.epsilon else 0) := by
  by_cases hm : γ = .C ∨ γ = .M
  · have hj : j ≠ 0 := fun he ↦ hlate ⟨hm,he⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hd : ∀ a : PPSet, a.descend γ = a.descendCM := by
      rcases hm with rfl|rfl <;> exact fun _ ↦ rfl
    refine ⟨i,by rw [hd,PPSet.mem_descendCM]; exact hn,?_,?_,?_⟩
    · ext k
      simp [hd,PPSet.mem_descendCM]
    · rcases hl with rfl|rfl
      · rcases hm with rfl|rfl <;> simp [RootType.pairStart,RootType.dualDescent] <;> omega
      · cases δ <;> simp [RootType.pairStart,RootType.dualDescent] at hm ⊢ <;> omega
    · simp [hm,PPSet.epsilon]
  · have hd : ∀ a : PPSet, a.descend γ = a := by
      cases γ <;> first | exact fun _ ↦ rfl | simp at hm
    refine ⟨j,by rwa [hd],by rw [hd,hd],?_,by simp [hm]⟩
    rcases hl with rfl|rfl
    · cases γ <;> first | rfl | simp at hm
    · cases δ <;> first | rfl | simp [RootType.dualDescent] at hm

private theorem first_choice {b : ℕ} (h : OrbitInput (b :: dp) τ.γ)
    (ht : (τ,w) ∈ extended (b :: dp) τ.γ)
    (hu : (τ,insert 0 w) ∈ extended (b :: dp) τ.γ)
    (hm : τ.γ = .C ∨ τ.γ = .M) (hn : 0 ∉ w) (hd : τ.depth ≠ 0) :
    τ.cycle (insert 0 w) = (τ.cycle w).flipFrom (τ.γ.pairStart 0) := by
  have hj := (primitive_zero_cm h hm).mp (selection_subset hu (Finset.mem_insert_self _ _))
  have hi : τ.γ.pairStart 0 = 1 := by rcases hm with h|h <;> rw [h] <;> rfl
  have hs : PPSet.descend (insert 0 w) τ.γ = w.descend τ.γ := by
    ext k
    rcases hm with hx|hx <;> simp [hx,PPSet.descend,PPSet.mem_descendCM]
  rw [cm_standard h hu hm τ.isDescent_descended hd hj.1.ne',
      cm_standard h ht hm τ.isDescent_descended hd hj.1.ne',hi,hs]
  simpa only [PPSet.epsilon,Finset.mem_insert_self,ite_true,ite_eq_right hn] using
    ACResult.flipFrom_cm (τ.descended.cycle (w.descend τ.γ))
      (τ.γ.cmExponent (↑τ.descended.signature.1,↑τ.descended.signature.2))
      (standardParameter (b :: dp) τ.γ)

theorem cycle_insert (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ)
    (hj : j ∈ primitivePairs dp γ) (hn : j ∉ w) :
    τ.cycle (insert j w) = (τ.cycle w).flipFrom (γ.pairStart j) := by
  induction dp generalizing τ w j γ with
  | nil =>
    have he := (mem_primitivePairs _ _ _).mp hj
    simp [row,regular] at he
  | cons b dp ih =>
    obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
    have hu := selection_change ht (Finset.insert_subset hj (selection_subset ht))
    by_cases hd : τ.depth = 0
    · rw [τ.cycle_empty _ hd,τ.cycle_empty _ hd]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pairStart_pos τ.γ j).ne'
      rw [hk]
      cases τ.γ <;> simp [AC.base,ACResult.flipFrom,ILS.flipFrom_cons] <;> rfl
    by_cases hm : (τ.γ = .C ∨ τ.γ = .M) ∧ j = 0
    · obtain ⟨hm,rfl⟩ := hm
      exact first_choice h ht hu hm hn hd
    have ka := τ.isDescent_descended
    have hl : τ.γ.IsLiftFrom τ.descended.γ := ka.label.symm ▸ τ.isLiftFrom_nextType
    obtain ⟨hi,hv⟩ := descent_input h ht ka
    obtain ⟨i,ha,he,hp,hf⟩ := lifting_index hl hn hm
    have hx := (descent_input h hu ka).2
    rw [he] at hx
    have hd' := ih hi hv (selection_subset hx (Finset.mem_insert_self i _)) ha
    rw [ka.cycle_step hd,ka.cycle_step hd,he,hf,hp,hd',ACResult.flipFrom_step _ (pairStart_pos _ _)]

end DualPart
