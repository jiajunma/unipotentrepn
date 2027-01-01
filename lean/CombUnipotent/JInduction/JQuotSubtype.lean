import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Restriction to the supported span uses the same linear evaluation. -/
theorem supported_map_apply (P : Representation ℂ G V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (c : ι → MonoidAlgebra ℂ G) (w : supportedSpan c) (u : U) :
    supportedMap P p f c w u = supportedRestriction P p f w.val u := by
  rfl

end BMSZ.Counting.JInduction
