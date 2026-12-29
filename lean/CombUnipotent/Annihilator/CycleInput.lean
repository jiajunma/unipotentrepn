import CombUnipotent.Annihilator.CoordinateSeries

/-!
# The graded multidegree statement needed for a cyclic highest quotient

The dimension is computed on the support of the filtered module.
No annihilator variety, orbit or Weyl action occurs in this input.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- A component of the largest possible dimension in X. -/
def TopPart (X Y : Set (Dual ℂ D.L)) : Prop :=
  Y ⊆ X ∧ closure Y = Y ∧ DualSpace.Irreducible Y ∧ DualSpace.dim Y = DualSpace.dim X

def topSpan (X : Set (Dual ℂ D.L)) : Submodule ℂ (B.h → ℂ) :=
  Submodule.span ℂ (R.cycle '' {Y | TopPart X Y})

/-- A first nonzero homogeneous term and its allowed subspace. -/
def FirstIn (B : Flag D) (f : B.Weight → ℂ) (m : ℕ)
    (U : Submodule ℂ (B.h → ℂ)) : Prop :=
  (∀ j < m, B.moment f j = 0) ∧ B.moment f m ≠ 0 ∧ B.moment f m ∈ U

/-- Issue 175. The common highest weight shift need not lie in the root lattice. -/
def CyclicTerms : Prop :=
  R.PositiveDirection → ∀ (ν : B.Weight) (M : Fibre D.U) (v : M.V),
    v ≠ 0 → R.Generates ν M v →
    DualSpace.dim (D.pbw.cyclic M v) ≤ R.positive.card →
    (Function.support (R.denominator (R.profile M))).Finite ∧
    FirstIn B (R.denominator (R.profile M))
      (R.positive.card - DualSpace.dim (D.pbw.cyclic M v)) (R.topSpan (D.pbw.cyclic M v))

end Flag.Roots
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D}

class GradedTerms (R : B.Roots) : Prop where
  leading : R.CyclicTerms

end BMSZ.LocalAssumptions
