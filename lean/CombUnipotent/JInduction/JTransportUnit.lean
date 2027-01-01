import CombUnipotent.JInduction.JTransportOne
import CombUnipotent.JInduction.JTransportAt
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The identity acts by the identity endomorphism. -/
theorem blockTransport_one (e : C × H ≃ G) (A : Representation ℂ H U) :
    blockTransport e A 1 = 1 := by
  apply LinearMap.ext
  intro B
  funext c
  apply LinearMap.ext
  intro v
  change blockTransport e A (1 : G × H) B c v = B c v
  rw [blockTransport_apply]
  have h := block_coordinate_one e c
  have hfst : (1 : G × H).1 = (1 : G) := rfl
  have hsnd : (1 : G × H).2 = (1 : H) := rfl
  simp only [hfst, hsnd, inv_one, h.1, h.2]
  have hA : ∀ u : U, A (1 : H) u = u := by
    intro u
    have hmap : A (1 : H) = (1 : Module.End ℂ U) := map_one A
    calc
      A (1 : H) u = (1 : Module.End ℂ U) u :=
        congrArg (fun f : Module.End ℂ U => f u) hmap
      _ = u := rfl
  simp only [hA]

end BMSZ.Counting.JInduction
