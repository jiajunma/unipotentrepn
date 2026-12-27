import CombUnipotent.CountingProof.LegacyLookupCM

/-! # Reading the actual list of keys for a special C or M shape -/

noncomputable section
namespace DualPart.Counting.LegacyLookupCM
open SignatureCounts
open scoped Classical
variable {dp : DualPart} {x : ℕ} {b : Bool} {w : PPSet}

/-- The special list has no duplicate dictionary keys in any enumeration order. -/
theorem keys_nodup (dp : DualPart) (b : Bool) {l : List PBP}
    (hl : l.Perm (atSelection dp (cmLabel b) ∅)) :
    (l.map fun a ↦ key a.descended).Nodup := by
  apply List.Nodup.map_on _ (hl.nodup_iff.mpr (nodup_atSelection _ _ _))
  intro a ha z hz h
  have ha' := (mem_atSelection ..).mp (hl.mem_iff.mp ha)
  have hz' := (mem_atSelection ..).mp (hl.mem_iff.mp hz)
  exact congrArg Subtype.val
    (special_injective dp b (a₁ := ⟨a,ha'⟩) (a₂ := ⟨z,hz'⟩) h)

/-- Equality search models lookup on the duplicate-free table. -/
def fetch (l : List PBP) (k : (PaintedYoungDiagram × PaintedYoungDiagram) × RootType) :=
  l.find? fun a ↦ decide (key a.descended = k)

theorem fetch_key (dp : DualPart) (b : Bool) {l : List PBP}
    (hl : l.Perm (atSelection dp (cmLabel b) ∅))
    (t : Paintings dp (cmLabel b) ∅) :
    fetch l (key t.val.descended) = some t.val := by
  unfold fetch
  cases he : l.find? (fun a ↦ decide (key a.descended = key t.val.descended)) with
  | none =>
    have hm := hl.mem_iff.mpr ((mem_atSelection ..).mpr t.property)
    exact absurd (decide_eq_true (show key t.val.descended = key t.val.descended from rfl))
      (List.find?_eq_none.mp he _ hm)
  | some a =>
    have ha := (mem_atSelection ..).mp (hl.mem_iff.mp (List.mem_of_find?_eq_some he))
    have hd := List.find?_some he
    have hh : key a.descended = key t.val.descended := of_decide_eq_true hd
    exact congrArg some (congrArg Subtype.val
      (special_injective dp b (a₁ := ⟨a,ha⟩) (a₂ := t) hh))

theorem fetch_step (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b))
    (e : Paintings dp (bdLabel b) w.descendCM ≃ Paintings dp (bdLabel b) ∅)
    (he : Preserves e) {l : List PBP}
    (hl : l.Perm (atSelection (x :: dp) (cmLabel b) ∅))
    (t : Paintings (x :: dp) (cmLabel b) w) :
    fetch l (request h hw e t) = some (step h hw e he t).val := by
  rw [← step_key h hw e he t]
  exact fetch_key _ _ hl _

end DualPart.Counting.LegacyLookupCM
