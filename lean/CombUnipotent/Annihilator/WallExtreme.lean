import CombUnipotent.Annihilator.WallSystem

/-! # An extreme normalized test in a finite family
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem extreme_test (s : Finset I) (hs : s.Nonempty) :
  ∃ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ t : ℝ, 0 < t → (∀ x, S.val b x + t * S.val c x = (1+t) * S.val a x) → b = a := by
  revert hs
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases hall : ∀ b ∈ s, ∀ c ∈ s, ∀ x, S.val b x = S.val c x
    · obtain ⟨a, ha⟩ := hs
      refine ⟨a, ha, ?_⟩
      intro b hb c hc t ht he
      exact S.separate (funext (hall b hb a ha))
    · have hex : ∃ b ∈ s, ∃ c ∈ s, ∃ x, S.val b x ≠ S.val c x := by
        by_contra h
        apply hall
        intro b hb c hc x
        by_contra hne
        exact h ⟨b, hb, c, hc, x, hne⟩
      obtain ⟨b, hb, c, hc, x, hne⟩ := hex
      obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image s (fun i => S.val i x) hs
      let u := s.filter (fun i => S.val i x = S.val d x)
      have hu : u.Nonempty := by
        exact ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
      have hus : u ⊂ s := by
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        have hbx : S.val b x = S.val d x := (Finset.mem_filter.mp (h hb)).2
        have hcx : S.val c x = S.val d x := (Finset.mem_filter.mp (h hc)).2
        exact hne (hbx.trans hcx.symm)
      obtain ⟨a, ha, hext⟩ := ih u hus hu
      have has : a ∈ s := (Finset.mem_filter.mp ha).1
      have hax : S.val a x = S.val d x := (Finset.mem_filter.mp ha).2
      refine ⟨a, has, ?_⟩
      intro i hi j hj t ht he
      have hix : S.val i x ≤ S.val a x := by
        rw [hax]
        exact hmax i hi
      have hjx : S.val j x ≤ S.val a x := by
        rw [hax]
        exact hmax j hj
      have htj := mul_le_mul_of_nonneg_left hjx ht.le
      have hEq := he x
      have hie : S.val i x = S.val a x := by
        linarith only [hix, htj, hEq]
      have hje : S.val j x = S.val a x := by
        apply mul_left_cancel₀ ht.ne'
        linarith only [hie, hEq]
      have hiu : i ∈ u := Finset.mem_filter.mpr ⟨hi, hie.trans hax⟩
      have hju : j ∈ u := Finset.mem_filter.mpr ⟨hj, hje.trans hax⟩
      exact hext i hiu j hju t ht he

end BMSZ.Counting.Continuation.AV.WallSystem
