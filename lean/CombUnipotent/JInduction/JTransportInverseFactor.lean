import CombUnipotent.JInduction.JTransportPair
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Identity for the left subgroup factor in restriction. -/
theorem block_inverse_factor (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (g : G) (c : C) :
    (e (blockDest e g c,1))⁻¹ * g = φ (blockEntry e g c) * (e (c,1))⁻¹ := by
  have h := block_coordinate e g c
  rw [he (blockDest e g c) (blockEntry e g c)] at h
  have aux : ∀ (A P B : G), g * B = A * P → A⁻¹ * g = P * B⁻¹ := by
    intro A P B hAB
    calc
      A⁻¹ * g = A⁻¹ * (g * B) * B⁻¹ := by simp [mul_assoc]
      _ = A⁻¹ * (A * P) * B⁻¹ := by rw [hAB]
      _ = P * B⁻¹ := by simp [mul_assoc]
  exact aux _ _ _ h

end BMSZ.Counting.JInduction
