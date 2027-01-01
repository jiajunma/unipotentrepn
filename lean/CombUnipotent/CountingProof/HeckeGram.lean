import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# The invariant Gram matrix for the character calculation in H11

The matrix sum works for every finite group. It permits passage to inverse
arguments without requiring a conjugacy theorem for Coxeter groups.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- The matrix representation in a chosen finite basis. -/
def actionMatrices (ρ : Representation ℂ G V) (d : Basis I ℂ V) : G →* Matrix I I ℂ :=
  (LinearMap.toMatrixAlgEquiv d).toAlgHom.toMonoidHom.comp ρ

/-- Sum of the pullbacks of the standard Hermitian form. -/
def finiteGram [Fintype G] (M : G →* Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ g : G, (M g)ᴴ * M g

end BMSZ.Counting.Hecke
