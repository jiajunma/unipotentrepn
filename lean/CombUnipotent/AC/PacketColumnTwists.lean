import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketColumnCard

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- Count both determinant choices for each admissible tail. -/
theorem tail_twists (hu : u.1 + u.2 = 2 * (m + 1)) :
    Nat.card (Tails m r u × Bool) = (classes r u).card * 2 := by
  rw [Nat.card_prod, tail_card hu, Nat.card_eq_fintype_card, Fintype.card_bool]

end BMSZ.AC.PacketDescent
