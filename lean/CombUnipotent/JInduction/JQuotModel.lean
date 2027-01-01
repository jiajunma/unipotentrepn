import CombUnipotent.JInduction.JRowSection
import CombUnipotent.JInduction.JRowAdd
import CombUnipotent.JInduction.JRowSmul
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The original left spans inside the group algebra, before quotienting. -/
def supportedSpan (c : ι → MonoidAlgebra ℂ G) : Submodule ℂ (MonoidAlgebra ℂ G) :=
  ⨆ j : ι, leftColumnSpan (c j)

/-- Restrict an action along the chosen section and project its value. -/
def supportedRestriction (P : Representation ℂ G V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) :
    MonoidAlgebra ℂ G →ₗ[ℂ] (U →ₗ[ℂ] Z) :=
  (LinearMap.compRight ℂ p).comp ((LinearMap.lcomp ℂ V f).comp P.asAlgebraHom.toLinearMap)

/-- The restriction on the actual sum of the original left spans. -/
def supportedMap (P : Representation ℂ G V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V)
    (c : ι → MonoidAlgebra ℂ G) : supportedSpan c →ₗ[ℂ] (U →ₗ[ℂ] Z) :=
  (supportedRestriction P p f).domRestrict (supportedSpan c)

/-- The normalized group algebra element which lifts a full operator column. -/
def supportedColumn [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z)
    (i : Z →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) : MonoidAlgebra ℂ G :=
  matrixLift S (T.comp (q.comp i))

end BMSZ.Counting.JInduction
