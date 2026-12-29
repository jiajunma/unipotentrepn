import CombUnipotent.Annihilator.WallSimple

/-! # Fewer separating tests after a simple crossing
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem pull_self (a : I) :
  S.pull a a = a := by
  apply S.separate
  funext x
  have h := S.transport a a x
  rw [S.neg a x, S.neg a S.base, S.unit a] at h
  linarith

theorem descend_card {a : I} (ha : S.Simple a) {x : X} (hx : S.val a x < 0)
    (hp : Function.Involutive (S.pull a)) (hs : S.pull a a = a) :
  (S.crossed (S.act a x)).card < (S.crossed x).card := by
  classical
  have ha_mem : a ∈ S.crossed x := by
    simpa [WallSystem.crossed] using hx
  have hsub : (S.crossed (S.act a x)).image (S.pull a) ⊆ (S.crossed x).erase a := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    have hb' : S.val b (S.act a x) < 0 := by
      simpa [WallSystem.crossed] using hb
    have hne : b ≠ a := by
      intro h
      rw [h, S.neg a x] at hb'
      linarith
    have hne_pull : S.pull a b ≠ a := by
      intro h
      apply hne
      exact hp.injective (by rw [h, hs])
    have hpos : 0 < S.val b (S.act a S.base) := ha b hne
    have hprod : S.val b (S.act a S.base) * S.val (S.pull a b) x < 0 := by
      rw [← S.transport a b x]
      exact hb'
    have hneg : S.val (S.pull a b) x < 0 := by
      by_contra h
      have hnonneg : 0 ≤ S.val (S.pull a b) x := le_of_not_gt h
      have hmul := mul_nonneg (le_of_lt hpos) hnonneg
      linarith
    have hmem : S.pull a b ∈ S.crossed x := by
      simpa [WallSystem.crossed] using hneg
    exact Finset.mem_erase.mpr ⟨hne_pull, hmem⟩
  have hle := Finset.card_le_card hsub
  have himage : ((S.crossed (S.act a x)).image (S.pull a)).card =
      (S.crossed (S.act a x)).card :=
    Finset.card_image_of_injective _ hp.injective
  rw [himage] at hle
  exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem ha_mem)

theorem descent {a : I} (ha : S.Simple a) {x : X} (hx : S.val a x < 0) :
    (S.crossed (S.act a x)).card < (S.crossed x).card :=
  S.descend_card ha hx (S.pull_twice a) (S.pull_self a)

end BMSZ.Counting.Continuation.AV.WallSystem
