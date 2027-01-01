import CombUnipotent.JInduction.JMatrixAction
import CombUnipotent.JInduction.JMatrixSum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.Projective

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Simultaneous evaluation of the specified group algebra elements. -/
def columnSamples (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) :
    Z →ₗ[ℂ] (ι → Z) := LinearMap.pi (fun j => S.asAlgebraHom (c j))

end BMSZ.Counting.JInduction
