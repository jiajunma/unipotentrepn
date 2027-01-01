import CombUnipotent.JInduction.JTransportLaw
import CombUnipotent.JInduction.JTransportOne
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Inverse translation reverses both coordinates. -/
theorem block_coordinate_inv (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (g : G) (c : C) : blockDest e g⁻¹ (blockDest e g c) = c ∧ blockEntry e g⁻¹ (blockDest e g c) = (blockEntry e g c)⁻¹ := by
  have hmul := block_coordinate_mul φ e he g⁻¹ g c
  constructor
  · rw [← hmul.1, inv_mul_cancel, (block_coordinate_one e c).1]
  · have hprod :
        blockEntry e g⁻¹ (blockDest e g c) * blockEntry e g c = 1 := by
      rw [← hmul.2, inv_mul_cancel, (block_coordinate_one e c).2]
    calc
      blockEntry e g⁻¹ (blockDest e g c) =
          blockEntry e g⁻¹ (blockDest e g c) *
            (blockEntry e g c * (blockEntry e g c)⁻¹) := by simp
      _ = (blockEntry e g⁻¹ (blockDest e g c) * blockEntry e g c) *
            (blockEntry e g c)⁻¹ := by rw [mul_assoc]
      _ = (blockEntry e g c)⁻¹ := by rw [hprod, one_mul]

end BMSZ.Counting.JInduction
