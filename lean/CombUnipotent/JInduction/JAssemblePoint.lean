import CombUnipotent.JInduction.JAssembleSingle
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The translated subgroup element is the chosen coset coordinate. -/
theorem coset_push_translate (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (c : C) (h : H) :
    (MonoidAlgebra.single (e (c,1)) (1 : ℂ)) * MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ ((MonoidAlgebra.single h (1 : ℂ))) = (MonoidAlgebra.single (e (c,h)) (1 : ℂ)) := by
  rw [coset_push_single, MonoidAlgebra.single_mul_single, one_mul, ← he c h]

end BMSZ.Counting.JInduction
