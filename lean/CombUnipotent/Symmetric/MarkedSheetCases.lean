import CombUnipotent.Symmetric.MarkedSheetRange

/-! # The two ranges in Counting (6.19) and the impossible signatures -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.SheetParameter
open BMSZ.Orbit BMSZ.UnitaryFock Roots

variable {n p : ℕ} {g : GroupLabel} {w : Fin n → ℤ}

theorem good_range (h : p ≠ goodBit n (TypeA.unitaryLabel g.1)) (x : Marked n) :
    sheetRange g p x ↔ atSignature g.2 x := by
  simp [sheetRange, atSignature, h]

theorem bad_range (h : p = goodBit n (TypeA.unitaryLabel g.1)) (x : Marked n) :
    sheetRange g p x ↔ x.perfect ∧ (n / 2, n / 2) = g.2 := by
  constructor
  · rintro ⟨hs, hn | hp⟩
    · exact (hn h).elim
    · exact ⟨hp, hp.signature.symm.trans hs⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp.signature.trans hs, Or.inr hp⟩

def goodEquiv (hw : Coset p w) (h : p ≠ goodBit n (TypeA.unitaryLabel g.1)) :
    Classes g w ≃ {x : Marked n // atSignature g.2 x} :=
  (quotientEquiv g hw).trans (Equiv.subtypeEquivRight (good_range h))

def pairedEquiv (hw : Coset p w) (h : p = goodBit n (TypeA.unitaryLabel g.1))
    (hs : (n / 2, n / 2) = g.2) : Classes g w ≃ {x : Marked n // x.perfect} :=
  (quotientEquiv g hw).trans (Equiv.subtypeEquivRight fun x ↦
    (bad_range h x).trans (and_iff_left hs))

theorem good_nonempty (hw : Coset p w) (h : p ≠ goodBit n (TypeA.unitaryLabel g.1)) :
    Nonempty (Classes g w) ↔ g.2.1 + g.2.2 = n :=
  (goodEquiv hw h).nonempty_congr.trans (signature_iff g.2)

theorem bad_nonempty (hw : Coset p w) (h : p = goodBit n (TypeA.unitaryLabel g.1)) :
    Nonempty (Classes g w) ↔ ∃ t, n = 2 * t ∧ g.2 = (t, t) := by
  rw [(quotientEquiv g hw).nonempty_congr]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hp, hs⟩ := (bad_range h x).mp hx
    exact ⟨x.profile.t, hp.rank, hs.symm.trans (by have := hp.rank; congr 1 <;> omega)⟩
  · rintro ⟨t, ht, hs⟩
    obtain ⟨x, hp⟩ := (perfect_iff_even (n := n)).mpr ⟨t, ht⟩
    refine ⟨x, (bad_range h x).mpr ⟨hp, ?_⟩⟩
    rw [hs, ht]
    simp

end BMSZ.Counting.Symmetric.Marked.SheetParameter
