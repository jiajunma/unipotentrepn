import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The translated extension term is independent of representatives. -/
theorem block_switch_term (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (d : C → G) (w : C → H) (B : C → Module.End ℂ U) (c : C) (v : U) : S (d c * φ (w c)) (a (A (w c)⁻¹ (B c v))) = S (d c) (a (B c v)) := by
  have hA : A (w c) (A ((w c)⁻¹) (B c v)) = B c v := by
    calc
      A (w c) (A ((w c)⁻¹) (B c v))
          = (A (w c) * A ((w c)⁻¹)) (B c v) := rfl
      _ = A (w c * (w c)⁻¹) (B c v) := by rw [← map_mul]
      _ = B c v := by simp
  have hinter := IntertwiningMap.isIntertwining A (S.comp φ) a (w c)
    (A ((w c)⁻¹) (B c v))
  change a (A (w c) (A ((w c)⁻¹) (B c v))) =
    S (φ (w c)) (a (A ((w c)⁻¹) (B c v))) at hinter
  have hφ : S (φ (w c)) (a (A ((w c)⁻¹) (B c v))) = a (B c v) := by
    rw [← hinter, hA]
  rw [map_mul]
  change S (d c) (S (φ (w c)) (a (A ((w c)⁻¹) (B c v)))) =
    S (d c) (a (B c v))
  rw [hφ]

end BMSZ.Counting.JInduction
