import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Invariants

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Extend the endomorphisms along the chosen translates of the subgroup embedding. -/
def blockEvaluate [Fintype C] (S : Representation ℂ G Z) (d : C → G) (a : U →ₗ[ℂ] Z) :
    (C → Module.End ℂ U) →ₗ[ℂ] (U →ₗ[ℂ] Z) :=
  ∑ c : C, (LinearMap.compRight ℂ ((S (d c)).comp a)).comp
    (LinearMap.proj (R := ℂ) (φ := fun _ : C => Module.End ℂ U) c)

/-- The family of translated restrictions with a common normalization. -/
def blockRestrict (S : Representation ℂ G Z) (d : C → G) (q : Z →ₗ[ℂ] U) (s : ℂ) :
    (U →ₗ[ℂ] Z) →ₗ[ℂ] (C → Module.End ℂ U) :=
  LinearMap.pi (φ := fun _ : C => Module.End ℂ U)
    fun c => s • LinearMap.compRight ℂ (q.comp (S (d c)⁻¹))

end BMSZ.Counting.JInduction
