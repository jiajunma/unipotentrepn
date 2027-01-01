import CombUnipotent.JInduction.JBlockRestrict
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The section uses the same coordinate change. -/
theorem block_switch_restrict (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : Representation.IntertwiningMap (S.comp φ) A) (d : C → G) (w : C → H) (z : ℂ) (T : U →ₗ[ℂ] Z) : blockRestrict S (fun c => d c * φ (w c)) q.toLinearMap z T = fun c => (A (w c)⁻¹).comp (blockRestrict S d q.toLinearMap z T c) := by
  funext c
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply, blockRestrict_apply, blockRestrict_apply]
  change z • q (S ((d c * φ (w c))⁻¹) (T v)) =
    A ((w c)⁻¹) (z • q (S (d c)⁻¹ (T v)))
  rw [mul_inv_rev, ← map_inv φ, map_mul S]
  change z • q (S (φ ((w c)⁻¹)) (S (d c)⁻¹ (T v))) =
    A ((w c)⁻¹) (z • q (S (d c)⁻¹ (T v)))
  rw [map_smul]
  exact congrArg (fun y : U => z • y)
    (IntertwiningMap.isIntertwining (S.comp φ) A q ((w c)⁻¹)
      (S (d c)⁻¹ (T v)))

end BMSZ.Counting.JInduction
