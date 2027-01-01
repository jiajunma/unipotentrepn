import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The span of extended translates is the image of the original span. -/
theorem matrix_translate_map (S : Representation ℂ G Z) (q : V →ₗ[ℂ] U) (a : U →ₗ[ℂ] Z) :
    (Submodule.span ℂ (Set.range fun h => (S h).comp a)).map (LinearMap.lcomp ℂ Z q) =
      Submodule.span ℂ (Set.range fun h => ((S h).comp a).comp q) := by
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨y, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(S h).comp a, ⟨h, rfl⟩, rfl⟩

end BMSZ.Counting.JInduction
