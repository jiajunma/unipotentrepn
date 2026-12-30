import CombUnipotent.Howe.MatchChart

/-! # Transport of complete and separated label sets -/

namespace BMSZ.Theory.GoodTower.Representatives
open BMSZ BMSZ.Theory BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant
open BMSZ.Theory.Langlands (pull)
open BMSZ.Theory.GoodTower.Representatives

/-- It suffices to identify the actions on admitted labels. The total enumeration can be arbitrary elsewhere. -/
theorem transport {G H α β : Type} [Group G] [Group H] {P : α → Action G} {I : Set α}
    (A : Representatives P I) (i : G ≃* H) (j : α → β) (Q : β → Action H)
    (hQ : ∀ a ∈ I, pull i.toMonoidHom (Q (j a)) = P a) :
  ∃ B : Representatives Q (j '' I), ∀ X, X ∈ B.cw ↔ pull i.toMonoidHom X ∈ A.cw := by
  refine ⟨⟨{X | pull i.toMonoidHom X ∈ A.cw}, ?_, ?_, ?_⟩, fun _ ↦ Iff.rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    change pull i.toMonoidHom (Q (j a)) ∈ A.cw
    rw [hQ a ha]
    exact A.member a ha
  · intro X hx
    obtain ⟨a, ha, m⟩ := A.complete _ hx
    refine ⟨j a, ⟨a, ha, rfl⟩, (match_chart i X (Q (j a))).mp ?_⟩
    rw [hQ a ha]
    exact m
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have m := (match_chart i _ _).mpr h
    rw [hQ a ha, hQ b hb] at m
    exact congrArg j (A.separate a ha b hb m)

end BMSZ.Theory.GoodTower.Representatives
