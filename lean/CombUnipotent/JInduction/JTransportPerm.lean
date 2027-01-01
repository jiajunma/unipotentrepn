import CombUnipotent.JInduction.JTransportInverse
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Each translation permutes the coset set. -/
theorem block_dest_bijective (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (g : G) :
    Function.Bijective (blockDest e g) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have ha := (block_coordinate_inv φ e he g a).1
    have hb := (block_coordinate_inv φ e he g b).1
    calc
      a = blockDest e g⁻¹ (blockDest e g a) := ha.symm
      _ = blockDest e g⁻¹ (blockDest e g b) := by rw [hab]
      _ = b := hb
  · intro c
    refine ⟨blockDest e g⁻¹ c, ?_⟩
    have h := (block_coordinate_inv φ e he g⁻¹ c).1
    rwa [inv_inv] at h

end BMSZ.Counting.JInduction
