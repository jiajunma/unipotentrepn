import CombUnipotent.CountingProof.OddShapes
import CombUnipotent.CountingProof.SwapB

/-! # Iterated deletion of primitive pairs -/

namespace DualPart

variable {dp : DualPart} {γ : RootType} {w : PPSet}

abbrev Erasures (dp : DualPart) (γ : RootType) :=
  ∀ {s : PPSet}, s ∈ selections dp γ → ∀ {k : ℕ}, k ∈ s →
    Paintings dp γ s ≃ Paintings dp γ (s.erase k)

/-- Remove the least selected index until the special shape is reached. -/
def reduceSelection {w : PPSet} (step : Erasures dp γ) (hw : w ∈ selections dp γ) :
    Paintings dp γ w ≃ Paintings dp γ ∅ :=
  if h : w.Nonempty then
    (step hw (w.min'_mem h)).trans
      (reduceSelection step (erase_mem_selections hw (w.min' h)))
  else by
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    subst w
    exact Equiv.refl _
termination_by w.card
decreasing_by exact Finset.card_erase_lt_of_mem (w.min'_mem h)

theorem reduceSelection_preserves {w : PPSet} (step : Erasures dp γ) {α : Type*} (f : PBP → α)
    (he : ∀ {s : PPSet} (hs : s ∈ selections dp γ) {k : ℕ} (hk : k ∈ s)
      (τ : Paintings dp γ s), f (step hs hk τ).val = f τ.val)
    (hw : w ∈ selections dp γ) (τ : Paintings dp γ w) :
    f (reduceSelection step hw τ).val = f τ.val := by
  rw [reduceSelection]
  split
  · rename_i h
    rw [Equiv.trans_apply,
      reduceSelection_preserves step f he (erase_mem_selections hw (w.min' h)),he]
  · rename_i h
    have he' := Finset.not_nonempty_iff_eq_empty.mp h
    subst w
    rfl
termination_by w.card
decreasing_by exact Finset.card_erase_lt_of_mem (w.min'_mem _)

def pairShiftD (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) :
    Paintings dp .D w ≃ Paintings dp .D ∅ :=
  reduceSelection (fun {_} hs {_} hk ↦ OddSwap.eraseD hg hs hk) hw

noncomputable def pairShiftAllC (hg : GoodParity dp .C) (hw : w ∈ selections dp .C) :
    Paintings dp .C w ≃ Paintings dp .C ∅ :=
  reduceSelection (fun {_} hs {_} hk ↦ OddSwap.eraseC hg hs hk) hw

theorem card_paintings_C (hg : GoodParity dp .C) (hw : w ∈ selections dp .C) :
    Fintype.card (Paintings dp .C w) = Fintype.card (Paintings dp .C ∅) :=
  Fintype.card_congr (pairShiftAllC hg hw)

theorem card_paintings_D (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) :
    Fintype.card (Paintings dp .D w) = Fintype.card (Paintings dp .D ∅) :=
  Fintype.card_congr (pairShiftD hg hw)

theorem pairShiftAllC_signature (hg : GoodParity dp .C) (hw : w ∈ selections dp .C)
    (τ : Paintings dp .C w) : (pairShiftAllC hg hw τ).val.signature = τ.val.signature := by
  have he : ∅ ∈ selections dp .C := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [signature_CM (Or.inl rfl) hg he,signature_CM (Or.inl rfl) hg hw]

theorem prop_10_2_C (hg : GoodParity dp .C) (hw : w ∈ selections dp .C) (pq : ℕ × ℕ) :
    cardAtSignature dp .C w pq = cardAtSignature dp .C ∅ pq :=
  cardAtSignature_of_equiv (pairShiftAllC hg hw) (pairShiftAllC_signature hg hw) pq

end DualPart
