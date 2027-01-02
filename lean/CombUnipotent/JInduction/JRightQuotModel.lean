import CombUnipotent.Annihilator.Detection
import CombUnipotent.JInduction.JBasalStrictRight
import Mathlib.RepresentationTheory.Subrepresentation

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : AV.RootAndCentre R] [AV.HighestCharacters Z]

/-- The principal span in the right action of the integral group. -/
def cellRightSpan (u : R.weyl) : Subrepresentation (rightAction P c lam) where
  toSubmodule := Z.doubleSpan P c lam u
  apply_mem_toSubmodule h {_} hx := Z.double_stable P c lam u h _ hx

/-- The strict span pulled back to the principal right subrepresentation. -/
def cellRightStrict (u : R.weyl) : Subrepresentation (Z.cellRightSpan P c lam u).toRepresentation where
  toSubmodule := (Z.strictSpan P c lam u).comap (Z.cellRightSpan P c lam u).toSubmodule.subtype
  apply_mem_toSubmodule h {x} hx := verma_cell_strict_right Z P c lam u h x.val hx

/-- Quotient a stable span by a subrepresentation in its own space. -/
def cellRightFactor {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ G M) (V : Subrepresentation ρ)
    (N : Subrepresentation V.toRepresentation) :=
  N.quotient

/-- The right integral group representation on the principal span modulo the strict span. -/
def cellRightQuotient (u : R.weyl) :=
  cellRightFactor (M := ↥(Coh (P.system c.χ lam))) (rightAction P c lam)
    (Z.cellRightSpan P c lam u) (Z.cellRightStrict P c lam u)

end BMSZ.Counting.Continuation.AV.Standards
