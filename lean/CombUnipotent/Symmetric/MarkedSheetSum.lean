import CombUnipotent.Symmetric.MarkedSheetOrbit

/-! # The two unitary orbit sums for Counting 7.3 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.SheetParameter
open BMSZ.Orbit BMSZ.UnitaryFock Roots

variable {n p : ℕ} {g : GroupLabel} {w : Fin n → ℤ} (hw : Coset p w)
  {U : Marked n → Prop} (r : Marked.Classes U → SheetParameter g w)

def orbitSum :=
  inducedSum (U := U) (fun c ↦ (r c).stabilizerAt hw) (fun c ↦ (r c).stabilizerSign hw)

theorem orbitSum_standard (hr : Represents U (fun c ↦ (r c).tag)) :
    (table U true).Standard (orbitSum hw r) :=
  inducedSum_standard true _ _ hr (fun c ↦ (r c).stabilizerAt_eq hw)
    (fun c ↦ (r c).stabilizerSign_eq hw)

theorem orbitSum_iso (hr : Represents U (fun c ↦ (r c).tag)) :
    Nonempty ((orbitSum hw r).Equiv (orbitRep U true)) :=
  inducedSum_iso true _ _ hr (fun c ↦ (r c).stabilizerAt_eq hw)
    (fun c ↦ (r c).stabilizerSign_eq hw)

theorem orbitSum_independent (s : Marked.Classes U → SheetParameter g w)
    (hr : Represents U (fun c ↦ (r c).tag)) (hs : Represents U (fun c ↦ (s c).tag)) :
    Nonempty ((orbitSum hw r).Equiv (orbitSum hw s)) :=
  CrossAction.char_iff.mp ((CrossAction.char_iff.mpr (orbitSum_iso hw r hr)).trans
    (CrossAction.char_iff.mpr (orbitSum_iso hw s hs)).symm)

theorem good_sum (h : p ≠ goodBit n (TypeA.unitaryLabel g.1)) :
    ∃ r : Marked.Classes (n := n) (atSignature g.2) → SheetParameter g w,
      Represents (atSignature g.2) (fun c ↦ (r c).tag) ∧
      Nonempty ((orbitSum hw r).Equiv (Cartans.unitary n g.2).rep) := by
  obtain ⟨r, hr⟩ := representatives hw (good_range h)
  exact ⟨r, hr, (unitaryCharts n g.2).iso (orbitSum_standard hw r hr)⟩

theorem bad_sum {t : ℕ} {w : Fin (2 * t) → ℤ} (hw : Coset p w)
    (h : p = goodBit (2 * t) (TypeA.unitaryLabel g.1)) (hs : g.2 = (t, t)) :
    ∃ r : Marked.Classes (n := 2 * t) perfect → SheetParameter g w,
      Represents perfect (fun c ↦ (r c).tag) ∧
      Nonempty ((orbitSum hw r).Equiv (Cartans.paired t false).rep) := by
  have he (x : Marked (2 * t)) : sheetRange g p x ↔ x.perfect := by
    rw [bad_range h]
    simp [hs]
  obtain ⟨r, hr⟩ := representatives hw he
  exact ⟨r, hr, (pairedCharts t true).iso (orbitSum_standard hw r hr)⟩

end BMSZ.Counting.Symmetric.Marked.SheetParameter
