import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JIntegralRestrict

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- One subgroup element computes the inverse translate in every representation. -/
theorem integral_translate_action (φ : H →* G) (P : Representation ℂ G V) (u : G) (c : MonoidAlgebra ℂ G) (a : MonoidAlgebra ℂ H) (h : MonoidAlgebra.single u⁻¹ (1 : ℂ) * c = MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ a) (x : V) : Representation.asAlgebraHom (P.comp φ) a x = P u⁻¹ (P.asAlgebraHom c x) := by
  rw [← integral_push_action φ P a, ← h, map_mul, Representation.asAlgebraHom_single_one] <;> rfl

end BMSZ.Counting.JInduction
