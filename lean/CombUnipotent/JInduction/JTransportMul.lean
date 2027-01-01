import CombUnipotent.JInduction.JTransportAtSource
import CombUnipotent.JInduction.JTransportPerm
import CombUnipotent.JInduction.JTransportLaw
import CombUnipotent.JInduction.JTransportNested
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The transport is a group action by linear maps. -/
theorem blockTransport_mul (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (x : G × H) (y : G × H) : blockTransport e A (x*y) = blockTransport e A x * blockTransport e A y := by
  apply LinearMap.ext
  intro B
  change blockTransport e A (x * y) B =
    blockTransport e A x (blockTransport e A y B)
  apply funext
  intro d
  obtain ⟨c, rfl⟩ := (block_dest_bijective φ e he (x * y).1).2 d
  apply LinearMap.ext
  intro v
  rw [blockTransport_source φ e he A (x * y) B c v]
  rw [show (x * y).1 = x.1 * y.1 from rfl,
    show (x * y).2 = x.2 * y.2 from rfl]
  obtain ⟨hdest, hentry⟩ := block_coordinate_mul φ e he x.1 y.1 c
  rw [hdest, blockTransport_comp_apply φ e he A x y B c v, hentry]

end BMSZ.Counting.JInduction
