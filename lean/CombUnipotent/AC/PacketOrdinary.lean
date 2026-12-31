import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketClassMem

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- Number of classes with no extra letter constraint. -/
theorem classes_ordinary (h : 0 < u.1 + u.2) :
    (classes false u).card = (if 0 < u.1 ∧ 0 < u.2 then 2 else 1) := by
  classical
  have hm (c : TailClass) : c ∈ classes false u ↔ Range c u := by
    rw [mem_classes]
    simp
  by_cases hpos : 0 < u.1 ∧ 0 < u.2
  · have h10 : u.1 ≠ 0 := by omega
    have he : classes false u = ({.DD, .RC} : Finset TailClass) := by
      ext c
      rw [hm c]
      cases c <;> simp [Range, hpos.1, hpos.2, h10]
    rw [he, if_pos hpos]
    simp
  · by_cases h1 : 0 < u.1
    · have h2 : u.2 = 0 := by
        by_contra hn
        exact hpos ⟨h1, Nat.pos_of_ne_zero hn⟩
      have h10 : u.1 ≠ 0 := by omega
      have he : classes false u = ({.RC} : Finset TailClass) := by
        ext c
        rw [hm c]
        cases c <;> simp [Range, h1, h2, h10]
      rw [he, if_neg hpos]
      simp
    · have h10 : u.1 = 0 := by omega
      have he : classes false u = ({.SS} : Finset TailClass) := by
        ext c
        rw [hm c]
        cases c <;> simp [Range, h10]
      rw [he, if_neg hpos]
      simp

end BMSZ.AC.PacketDescent
