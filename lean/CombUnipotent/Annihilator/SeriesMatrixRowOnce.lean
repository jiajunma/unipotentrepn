import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixDistinct

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The unique label in a column cannot occur elsewhere. -/
theorem matrix_row_once (ks : L → List Γ) (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i))) (h : ∀ i, ∃ a, ks i = [a]) (i j : L) (a : Γ) (ha : a ∈ ks i) (hb : a ∈ ks j) : i = j := by
  obtain ⟨b, hbi⟩ := h i
  obtain ⟨c, hcj⟩ := h j
  rw [hbi] at ha
  rw [hcj] at hb
  have hbc : b = c :=
    (List.mem_singleton.mp ha).symm.trans (List.mem_singleton.mp hb)
  exact matrix_distinct ks hi i j (by rw [hbi, hcj, hbc])

end BMSZ.Counting.Continuation.AV.Packet
