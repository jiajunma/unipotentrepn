import CombUnipotent.JInduction.JTensorMap
import CombUnipotent.JInduction.JTensorRange
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The orbit of an embedding followed by a projection spans the tensor range. -/
theorem biExtension_span [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (a : U →ₗ[ℂ] Z) (ha : Submodule.span ℂ (Set.range fun h => (S h).comp a) = ⊤) : Submodule.span ℂ (Set.range fun h => ((S h).comp a).comp q) = LinearMap.range (biExtension S A q) := by
  rw [← matrix_translate_map S q a, ha, Submodule.map_top]
  exact (biExtension_range S A q).symm

end BMSZ.Counting.JInduction
