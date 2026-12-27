import CombUnipotent.CountingProof.LegacyLookupBDStep
import CombUnipotent.CountingProof.LegacyLookupCM

/-! # The special B or D table, in any enumeration order -/

noncomputable section
namespace DualPart.Counting.LegacyLookupBD
open BMSZ.Orbit SignatureCounts
open scoped Classical

variable {dp : DualPart} {x : ℕ} {b : Bool} {w : PPSet}

theorem after_cm (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b))
    (e : Paintings dp (bdLabel b) w.descendCM ≃ Paintings dp (bdLabel b) ∅)
    (he : LegacyLookupCM.Preserves e) :
    Preserves h hw (LegacyLookupCM.step h hw e he) :=
  LegacyLookupCM.step_signature h hw e he

theorem before_cm (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (bd_cm_selection h hw) e) :
    LegacyLookupCM.Preserves (step h hw e he) :=
  step_preserves h hw e he

/-- At the empty choice no selected-pair correction is needed. -/
theorem specialKey_eq (h : OrbitInput (x :: dp) (bdLabel b))
    (s : Source (x :: dp) b ∅) :
    specialKey h s = key b s.val s.val.descended := by
  simp only [specialKey, request, Equiv.refl_apply, down_special]

theorem keys_nodup (h : OrbitInput (x :: dp) (bdLabel b)) {l : List PBP}
    (hl : l.Perm (atSelection (x :: dp) (bdLabel b) ∅)) :
    (l.map fun a ↦ key b a a.descended).Nodup := by
  apply List.Nodup.map_on _ (hl.nodup_iff.mpr (nodup_atSelection _ _ _))
  intro a ha u hu hk
  let s : Source (x :: dp) b ∅ := ⟨a,(mem_atSelection ..).mp (hl.mem_iff.mp ha)⟩
  let t : Source (x :: dp) b ∅ := ⟨u,(mem_atSelection ..).mp (hl.mem_iff.mp hu)⟩
  have he : s = t := specialKey_injective h
    ((specialKey_eq h s).trans (hk.trans (specialKey_eq h t).symm))
  exact congrArg Subtype.val he

def fetch (b : Bool) (l : List PBP)
    (k : (PaintedYoungDiagram × PaintedYoungDiagram) × (ℕ × ℕ) × Fin 2) :=
  l.find? fun a ↦ decide (key b a a.descended = k)

theorem fetch_key (h : OrbitInput (x :: dp) (bdLabel b)) {l : List PBP}
    (hl : l.Perm (atSelection (x :: dp) (bdLabel b) ∅))
    (s : Source (x :: dp) b ∅) :
    fetch b l (specialKey h s) = some s.val := by
  unfold fetch
  cases hf : l.find? (fun a ↦ decide (key b a a.descended = specialKey h s)) with
  | none =>
    have hm := hl.mem_iff.mpr ((mem_atSelection ..).mpr s.property)
    exact absurd (decide_eq_true (specialKey_eq h s).symm) (List.find?_eq_none.mp hf _ hm)
  | some u =>
    have hu := (mem_atSelection ..).mp (hl.mem_iff.mp (List.mem_of_find?_eq_some hf))
    let t : Source (x :: dp) b ∅ := ⟨u,hu⟩
    have hd := List.find?_some hf
    have hk : key b u u.descended = specialKey h s := of_decide_eq_true hd
    have ht := specialKey_injective h ((specialKey_eq h t).trans hk)
    exact congrArg some (congrArg Subtype.val ht)

theorem fetch_step (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (bd_cm_selection h hw) e) {l : List PBP}
    (hl : l.Perm (atSelection (x :: dp) (bdLabel b) ∅))
    (t : Source (x :: dp) b w) :
    fetch b l (request h hw e t) = some (step h hw e he t).val := by
  rw [← step_key h hw e he t]
  exact fetch_key h hl _

end DualPart.Counting.LegacyLookupBD
