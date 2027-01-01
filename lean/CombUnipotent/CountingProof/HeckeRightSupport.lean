import CombUnipotent.CountingProof.HeckeRightType

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [Fintype W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The unnormalized right character convolution on the regular module. -/
def regularProjection (X : Representation ℂ W V) (u : W → ℂ) : W → ℂ :=
  ∑ g : W, X.character g⁻¹ • doubleAction W (1, g) u

/-- A diagonal coefficient in the given basis. -/
def regularDiagonal (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (i : W) : ℂ :=
  d.repr (regularProjection X (d i)) i

/-- Stability under the full product of the two regular actions. -/
def BiStable (U : Submodule ℂ (W → ℂ)) : Prop :=
  ∀ p : W × W, ∀ u ∈ U, doubleAction W p u ∈ U

/-- The principal span of the regular product action. -/
def principalSpan (d : Basis W ℂ (W → ℂ)) (i : W) : Submodule ℂ (W → ℂ) :=
  Wall.basal d {j | Wall.reach (doubleAction W) d i j}

/-- The double cell through an index in a basis of the regular action. -/
def regularCell (d : Basis W ℂ (W → ℂ)) (i : W) : Set W :=
  Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d i

end BMSZ.Counting.Hecke
