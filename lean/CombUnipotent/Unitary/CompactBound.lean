import CombUnipotent.Unitary.CycleLength
import CombUnipotent.Unitary.CompactMoment

/-! # Evaluate the compact associated-character inequality orbit by orbit -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

open BMSZ.Orbit.SYD

/-- Rank version of the associated-character upper bound. Each possible
descent of a fixed top orbit contributes its rank at most once. -/
def Upper (t : PUP) (large small : SYD → ℕ) : Prop :=
  ∀ F, 0 < large F →
    F.cols = t.shape.colLens ∧ F.sig = t.group.2 ∧
    ∃ L : Finset SYD, (∀ E ∈ L, Graded.Incidence F E) ∧
      large F ≤ ∑ E ∈ L, small E

theorem collapse {t : PUP} {u d : SYD → ℕ} (h : Upper t u d)
    {F : SYD} (hf : 0 < u F) :
    F.cols = t.shape.colLens ∧ F.sig = t.group.2 ∧ u F ≤ d (oppose F.tail) := by
  obtain ⟨hc,hs,L,hi,hle⟩ := h F hf
  refine ⟨hc,hs,hle.trans ?_⟩
  have hL : L ⊆ {oppose F.tail} := by
    intro E he
    exact Finset.mem_singleton.mpr (hi E he).forced
  simpa only [Finset.sum_singleton] using Finset.sum_le_sum_of_subset hL (f := d)

theorem upper_step {t : PUP} {u d w : SYD → ℕ} (h : Upper t u d)
    (hd : ∀ F, d (oppose F) = w F) (hw : AtMost w t.descend.signData) :
    AtMost u t.signData := by
  intro F hf
  obtain ⟨hc,hs,hb⟩ := collapse h hf
  rw [hd] at hb
  obtain ⟨ht,h₁⟩ := hw F.tail (hf.trans_le hb)
  rw [PUP.descend_eq] at ht
  refine ⟨powers_ext (hc.trans t.shape_eq.symm) ?_,hb.trans h₁⟩
  rintro (_|i)
  · rw [powers_zero,powers_zero,hs,t.signature_eq]
    rfl
  · rw [powers_succ,powers_succ,ht]

theorem printed_step {t : PUP} {u d : SYD → ℕ} (h : Upper t u d)
    {E F : SYD} (hd : AtMost d E) (hf : 0 < u F) :
    F.cols = t.shape.colLens ∧ F.sig = t.group.2 ∧
      Profile.source false F = E ∧ u F ≤ 1 := by
  obtain ⟨hc,hs,hb⟩ := collapse h hf
  obtain ⟨he,h₁⟩ := hd _ (hf.trans_le hb)
  exact ⟨hc,hs,he,hb.trans h₁⟩

end BMSZ.Theory.UnitaryLift
