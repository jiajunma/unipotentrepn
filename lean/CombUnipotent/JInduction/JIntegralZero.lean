import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JIntegralTranslate

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Lower degree vanishing survives restriction and translation. -/
theorem integral_translate_zero (φ : H →* G) (P : Representation ℂ G V) (u : G) (c : MonoidAlgebra ℂ G) (a : MonoidAlgebra ℂ H) (h : MonoidAlgebra.single u⁻¹ (1 : ℂ) * c = MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ a) (hz : P.asAlgebraHom c = 0) : Representation.asAlgebraHom (P.comp φ) a = 0 := by
  apply LinearMap.ext
  intro x
  rw [integral_translate_action φ P u c a h x, hz, LinearMap.zero_apply, map_zero]

end BMSZ.Counting.JInduction
