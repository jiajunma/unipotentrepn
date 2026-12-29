import CombUnipotent.Symmetric.MarkedSheetComparison

/-! # Signature and parity conditions for the unitary quotient -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant Roots

variable {n p : ℕ} {g : GroupLabel} {w : Fin n → ℤ}

def sheetRange (g : GroupLabel) (p : ℕ) (x : Marked n) : Prop :=
  x.profile.signature = g.2 ∧ (p ≠ goodBit n (TypeA.unitaryLabel g.1) ∨ x.perfect)

theorem SheetParameter.signature (P : SheetParameter g w) : P.x.profile.signature = g.2 :=
  (sheet_frame_iff P.x g).mp ⟨P.B, P.frame, P.marks⟩

theorem SheetParameter.parity (P : SheetParameter g w) (hw : Coset p w) :
    p ≠ goodBit n (TypeA.unitaryLabel g.1) ∨ P.x.perfect := by
  have h := P.x.unitary_subsingleton g.1 P.order P.x.matchingSigns (arrange P.order w)
  exact (P.x.unitary_coset g.1 P.order P.x.matchingSigns _ (arrange_coset _ hw)).mp
    ⟨⟨⟨P.family⟩, fun _ ↦ h.elim _ _⟩⟩

theorem SheetParameter.mem_range (P : SheetParameter g w) (hw : Coset p w) :
    sheetRange g p P.tag := by
  refine ⟨?_, (P.parity hw).imp_right (move_perfect (x := P.x) (g := P.order) rfl).mp⟩
  rw [tag, profile_move, P.signature]

theorem SheetParameter.range_iff (g : GroupLabel) (hw : Coset p w) (x : Marked n) :
    (∃ P : SheetParameter g w, P.tag = x) ↔ sheetRange g p x := by
  constructor
  · rintro ⟨P, rfl⟩
    exact P.mem_range hw
  · rintro ⟨hs, hp⟩
    obtain ⟨B, h, he⟩ := (sheet_frame_iff x g).mpr hs
    obtain ⟨γ⟩ := (x.unitary_coset g.1 1 x.matchingSigns _ (arrange_coset 1 hw)).mpr hp
    exact ⟨⟨x, B, h, he, 1, γ.default⟩, one_smul _ x⟩

def SheetParameter.conjugacy (g : GroupLabel) (w : Fin n → ℤ) : Setoid (SheetParameter g w) :=
  parameterSetoid (fun P Q ↦ P.triple.Conjugate Q.triple) SheetParameter.tag
    SheetParameter.conjugate_iff

abbrev SheetParameter.Classes (g : GroupLabel) (w : Fin n → ℤ) :=
  Quotient (SheetParameter.conjugacy g w)

def SheetParameter.quotientEquiv (g : GroupLabel) (hw : Coset p w) :
    SheetParameter.Classes g w ≃ {x : Marked n // sheetRange g p x} :=
  classEquiv _ _ SheetParameter.conjugate_iff _ (SheetParameter.range_iff g hw)

theorem SheetParameter.quotientEquiv_mk (hw : Coset p w) (P : SheetParameter g w) :
    (SheetParameter.quotientEquiv g hw (Quotient.mk _ P)).val = P.tag := rfl

end BMSZ.Counting.Symmetric.Marked
