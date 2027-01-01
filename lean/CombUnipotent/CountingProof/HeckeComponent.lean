import CombUnipotent.Cartans.RealParameterSliceQuotient
import CombUnipotent.Cartans.RealParameterDoubleSpan
import Mathlib.RepresentationTheory.Character

/-!
# Coordinates on a single component

These are the entries in the double cell quotient of Counting H11 when the
acting group is a product. In particular, the basis indices in the other
reachable components do not occur in the matrix.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Coefficient with source i and target j. -/
def basedEntry (g : G) (i j : I) : ℂ := d.repr (ρ g (d i)) j

/-- The indices that both reach the origin and are reachable from it. -/
abbrev Component := ↥(Wall.cell ρ d o)

/-- The inclusion of the indices of a component. -/
def componentIncl : Component ρ d o ↪ I := Function.Embedding.subtype _

variable [Fintype I]

/-- The matrix retaining precisely the rows and columns of one component. -/
def componentOperator (g : G) : Module.End ℂ (Component ρ d o → ℂ) :=
  (Pi.basisFun ℂ (Component ρ d o)).constr ℂ fun j k => basedEntry ρ d g j.val k.val

end BMSZ.Counting.Hecke
