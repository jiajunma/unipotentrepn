import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JAssembleSingle

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Extension along a group homomorphism computes restriction on every group algebra element. -/
theorem integral_push_action (φ : H →* G) (P : Representation ℂ G V) (a : MonoidAlgebra ℂ H) : P.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ a) = Representation.asAlgebraHom (P.comp φ) a := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
      change P.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ (MonoidAlgebra.single h 1)) =
        Representation.asAlgebraHom (P.comp φ) (MonoidAlgebra.single h 1)
      simp only [coset_push_single, Representation.asAlgebraHom_single_one]
      rfl
  | add a b ha hb =>
      simp only [map_add, ha, hb]
  | smul r a ha =>
      simp only [map_smul, ha]

end BMSZ.Counting.JInduction
