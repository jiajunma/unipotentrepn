import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # The singular fibre sum is the Boolean indicator of δ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (d : Fin l → ℕ) (δ : Bool)

/-- The singular fibre sum is the Boolean indicator of δ. -/
theorem pencil_fibre_singular (h : δ = true → 0 < l) : (∑ i : Fin l, if i.val = 0 ∧ δ = true then (1 : ℕ) else 0) = if δ then 1 else 0 := by
  classical
  cases δ with
  | false => simp
  | true =>
      have h0 : 0 < l := h rfl
      let z : Fin l := ⟨0, h0⟩
      calc
        (∑ i : Fin l, if i.val = 0 ∧ true = true then (1 : ℕ) else 0) =
            (if z.val = 0 ∧ true = true then (1 : ℕ) else 0) := by
          apply Finset.sum_eq_single z
          · intro b hb hbz
            have hbv : b.val ≠ 0 := by
              intro hbv
              apply hbz
              apply Fin.ext
              simpa [z] using hbv
            simp [hbv]
          · intro hz
            exact (hz (Finset.mem_univ z)).elim
        _ = if true then (1 : ℕ) else 0 := by
          simp [z]

end BMSZ.Theory.LeviExtension.Effective
