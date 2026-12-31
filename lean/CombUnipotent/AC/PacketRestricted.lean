import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketClassMem

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- The restricted count at both corrected axes. -/
theorem classes_restricted (h : 2 ≤ u.1 + u.2) :
    (classes true u).card = (if u.2 = 0 then 0 else if 0 < u.1 ∧ 1 < u.2 then 2 else 1) := by
  classical
  by_cases hb : u.2 = 0
  · have heq : classes true u = (∅ : Finset TailClass) := by
      ext c
      cases c <;> simp [mem_classes, Range, HasSC, hb]
    simp [hb, heq]
  · by_cases ha : u.1 = 0
    · have heq : classes true u = ({TailClass.SS} : Finset TailClass) := by
        ext c
        cases c <;> simp [mem_classes, Range, HasSC, ha, hb] <;> omega
      simp [hb, ha, heq]
    · have ha' : 0 < u.1 := by omega
      by_cases hb1 : 1 < u.2
      · have heq : classes true u = ({TailClass.DD, TailClass.RC} : Finset TailClass) := by
          ext c
          cases c <;> simp [mem_classes, Range, HasSC, ha, ha', hb, hb1] <;> omega
        simp [hb, ha, ha', hb1, heq]
      · have heq : classes true u = ({TailClass.RC} : Finset TailClass) := by
          ext c
          cases c <;> simp [mem_classes, Range, HasSC, ha, ha', hb, hb1] <;> omega
        simp [hb, ha, ha', hb1, heq]

end BMSZ.AC.PacketDescent
