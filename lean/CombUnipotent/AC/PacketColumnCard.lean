import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketColumnLabel
import CombUnipotent.AC.PacketColumnUnique
import CombUnipotent.AC.PacketColumnExists

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- Counting admissible columns by their three tail classes. -/
theorem tail_card (hu : u.1 + u.2 = 2 * (m + 1)) :
    Nat.card (Tails m r u) = (classes r u).card := by
  classical
  let f : Tails m r u → ↥(classes r u) :=
    fun t => ⟨tailClass t.val.val, tail_label_mem t⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply tail_label_injective
      exact congrArg Subtype.val h
    · intro c
      obtain ⟨t, ht⟩ := tail_label_surjective hu c.1 c.2
      refine ⟨t, ?_⟩
      apply Subtype.ext
      exact ht
  calc
    Nat.card (Tails m r u) = Nat.card ↥(classes r u) :=
      Nat.card_congr (Equiv.ofBijective f hf)
    _ = (classes r u).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end BMSZ.AC.PacketDescent
