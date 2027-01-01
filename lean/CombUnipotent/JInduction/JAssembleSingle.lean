import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Map a subgroup singleton into the ambient algebra. -/
theorem coset_push_single (φ : H →* G) (h : H) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ ((MonoidAlgebra.single h (1 : ℂ))) = (MonoidAlgebra.single (φ h) (1 : ℂ)) := by
  change MonoidAlgebra.mapDomain φ (MonoidAlgebra.single h (1 : ℂ)) = _
  rw [MonoidAlgebra.mapDomain_single]

end BMSZ.Counting.JInduction
