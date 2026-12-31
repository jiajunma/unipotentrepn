import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketColumnTwists
import CombUnipotent.AC.PacketOrdinary
import CombUnipotent.AC.PacketRestricted

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- Tail capacity at nonnegative exponents including both axes. -/
theorem tail_capacity_nat (hu : u.1 + u.2 = 2 * (m + 1)) :
    Nat.card (Tails m r u × Bool) =
      choices (u.1 : ℤ) * choices ((u.2 : ℤ) - (if r then 1 else 0)) := by
  have hpos : 0 < u.1 + u.2 := by omega
  have htwo : 2 ≤ u.1 + u.2 := by omega
  cases r with
  | false =>
      rw [tail_twists hu, classes_ordinary hpos]
      simp [choices] <;> split_ifs <;> omega
  | true =>
      rw [tail_twists hu, classes_restricted htwo]
      simp [choices] <;> split_ifs <;> omega

end BMSZ.AC.PacketDescent
