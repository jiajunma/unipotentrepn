import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketCapacityNat

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- Corrected PC5 capacity on the actual columns and determinant bit. -/
theorem orthogonal_tail_capacity (m : ℕ) (r : Bool) (a b : ℤ)
    (ht : a + b = 2 * ((m : ℤ) + 1)) :
    capacity m r a b = choices a * choices (b - (if r then 1 else 0)) := by
  by_cases ha0 : a < 0
  · simp [capacity, choices, ha0]
  · by_cases hb0 : b < 0
    · have hsub : b - (if r then 1 else 0) < 0 := by
        cases r <;> simp <;> omega
      simp [capacity, choices, ha0, hb0, hsub]
    · have ha : 0 ≤ a := by omega
      have hb : 0 ≤ b := by omega
      have hab : ¬ (a < 0 ∨ b < 0) := by omega
      have hu : a.toNat + b.toNat = 2 * (m + 1) := by
        have hta : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
        have htb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
        omega
      unfold capacity
      rw [if_neg hab]
      rw [tail_capacity_nat (m := m) (r := r)
        (u := (a.toNat, b.toNat)) hu]
      rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]

end BMSZ.AC.PacketDescent
