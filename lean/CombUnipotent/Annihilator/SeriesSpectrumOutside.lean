import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumVanish

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- At the row under comparison every other term agrees. -/
theorem spectrum_outside (m l : Fin n → ℕ) (r : Fin n) (h : ∀ k : Fin n, r < k → m k = l k) (k : Fin n) (hk : k ≠ r) : m k * BMSZ.Counting.Continuation.AV.Packet.stringCount k.val r.val = l k * BMSZ.Counting.Continuation.AV.Packet.stringCount k.val r.val := by
  rcases lt_or_gt_of_ne hk with hkr | hrk
  · have hval : k.val < r.val := hkr
    simp [spectrum_vanish k.val r.val hval]
  · rw [h k hrk]

end BMSZ.Counting.Continuation.AV.Packet
