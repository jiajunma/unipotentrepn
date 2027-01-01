import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Compatibility of a postcomposition on vectors. -/
theorem matrix_post_apply (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (i : S.IntertwiningMap P) (a : A.IntertwiningMap (S.comp φ)) (hpost : post φ A i a = f) (u : U) : i (a u) = f u := by
  exact congrArg (fun z : A.IntertwiningMap (P.comp φ) => z u) hpost

end BMSZ.Counting.JInduction
