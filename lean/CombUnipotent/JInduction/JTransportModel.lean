import CombUnipotent.JInduction.JTensorOperator
import CombUnipotent.CountingProof.HOneCosProduct

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Target coset of the given translate. -/
def blockDest (e : C × H ≃ G) (g : G) (c : C) : C :=
  (e.symm (g * e (c,1))).1

/-- The subgroup component of the translate in its target coset. -/
def blockEntry (e : C × H ≃ G) (g : G) (c : C) : H :=
  (e.symm (g * e (c,1))).2

/-- The left and right actions in the chosen coordinates, evaluated at the output index. -/
def blockTransport (e : C × H ≃ G) (A : Representation ℂ H U) (x : G × H) :
    Module.End ℂ (C → Module.End ℂ U) :=
  LinearMap.pi (φ := fun _ : C => Module.End ℂ U) fun c =>
    (biOperators A A ((blockEntry e x.1⁻¹ c)⁻¹, x.2)).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : C => Module.End ℂ U) (blockDest e x.1⁻¹ c))

end BMSZ.Counting.JInduction
