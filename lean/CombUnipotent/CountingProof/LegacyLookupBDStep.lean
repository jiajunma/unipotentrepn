import CombUnipotent.CountingProof.LegacyLookupBDTransfer
import CombUnipotent.CountingProof.Independence

/-! # The unique-hit lookup gives a bijection, with the full outer tail -/

noncomputable section
namespace DualPart.Counting.LegacyLookupBD
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x : ℕ}
    (h : OrbitInput (x :: dp) (bdLabel b)) (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (bd_cm_selection h hw) e)

def hit (t : Source (x :: dp) b w) : Source (x :: dp) b ∅ :=
  (matched h hw e he t).choose

theorem hit_bijective : Function.Bijective (hit h hw e he) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,Fintype.card_congr (toSpecial h.parity hw)⟩
  intro t u hu
  have ha : specialKey h (hit h hw e he t) = request h hw e t :=
    (matched h hw e he t).choose_spec.1
  rw [hu] at ha
  exact request_injective h hw e (ha.symm.trans (matched h hw e he u).choose_spec.1)

def step : Source (x :: dp) b w ≃ Source (x :: dp) b ∅ :=
  Equiv.ofBijective _ (hit_bijective h hw e he)

theorem step_key (t : Source (x :: dp) b w) :
    specialKey h (step h hw e he t) = request h hw e t :=
  (matched h hw e he t).choose_spec.1

theorem step_preserves (t : Source (x :: dp) b w) :
    (step h hw e he t).val.signature = t.val.signature ∧
    (step h hw e he t).val.selectedTail.Perm t.val.selectedTail :=
  (matched h hw e he t).choose_spec.2

theorem step_signature (t : Source (x :: dp) b w) :
    (step h hw e he t).val.signature = t.val.signature :=
  (step_preserves h hw e he t).1

theorem step_tail (t : Source (x :: dp) b w) :
    (step h hw e he t).val.selectedTail.Perm t.val.selectedTail :=
  (step_preserves h hw e he t).2

theorem step_empty (e : Paintings dp (cmLabel b) ∅ ≃ Paintings dp (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (w := ∅) (by simp [selections]) e)
    (he₀ : ∀ a, (e a).val = a.val) (t : Source (x :: dp) b ∅) :
    step h (w := ∅) (by simp [selections]) e he t = t := by
  apply specialKey_injective h
  refine (step_key h (w := ∅) (by simp [selections]) e he t).trans ?_
  simp only [request,specialKey,Equiv.refl_apply, he₀]

end DualPart.Counting.LegacyLookupBD
