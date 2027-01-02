import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRangeRead

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- Pushing a finitely supported group algebra element into the ambient group is injective. -/
theorem integral_range_injective (K : Subgroup G) : Function.Injective (MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype) := by
  intro a b h
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro x
  rw [← integral_range_coeff K a x, ← integral_range_coeff K b x, h]

end BMSZ.Counting.JInduction
