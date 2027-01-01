import CombUnipotent.JInduction.JTransportPair
import CombUnipotent.JInduction.JTransportProduct
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Composition of both coset coordinates. -/
theorem block_coordinate_mul (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (g : G) (g' : G) (c : C) : blockDest e (g*g') c = blockDest e g (blockDest e g' c) ∧ blockEntry e (g*g') c = blockEntry e g (blockDest e g' c) * blockEntry e g' c := by
  have hcomp :
      (g * g') * e (c, 1) =
        e (blockDest e g (blockDest e g' c),
          blockEntry e g (blockDest e g' c) * blockEntry e g' c) := by
    calc
      (g * g') * e (c, 1) = g * (g' * e (c, 1)) :=
        mul_assoc g g' (e (c, 1))
      _ = g * e (blockDest e g' c, blockEntry e g' c) := by
        rw [block_coordinate e g' c]
      _ = e (blockDest e g (blockDest e g' c),
          blockEntry e g (blockDest e g' c) * blockEntry e g' c) :=
        block_coordinate_product φ e he g (blockDest e g' c) (blockEntry e g' c)
  have hpair :
      (blockDest e (g * g') c, blockEntry e (g * g') c) =
        (blockDest e g (blockDest e g' c),
          blockEntry e g (blockDest e g' c) * blockEntry e g' c) := by
    apply e.injective
    rw [← block_coordinate e (g * g') c]
    exact hcomp
  injection hpair with h1 h2
  exact ⟨h1, h2⟩

end BMSZ.Counting.JInduction
