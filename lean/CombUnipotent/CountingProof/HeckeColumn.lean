import CombUnipotent.CountingProof.HeckeAction

/-!
# Bar-fixed columns for the regular Hecke module

The normalization is that of H1 in Counting, with the coefficient
of a simple descent equal to the inverse variable minus the variable.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Only strictly positive powers of the Laurent variable occur. -/
def StrictPowers (p : Scalars) : Prop :=
  ∀ n : ℤ, n ≤ 0 → p.coeff n = 0

/-- Conditions on a column in the standard coordinates of the regular module. -/
def IsColumn (y : W) (f : Regular W) : Prop :=
  bar cs f = f ∧ f y = 1 ∧
  (∀ z, ¬ BruhatLE cs z y → f z = 0) ∧
  ∀ z, z ≠ y → StrictPowers (f z)

/-- Left action of the simple generator shifted by the positive variable. -/
def shifted (i : B) : Module.End Scalars (Regular W) :=
  actLeft cs i + (LaurentPolynomial.T 1 : Scalars) • (1 : Module.End Scalars (Regular W))

/-- Indices in the lower set with the specified left descent. -/
def descentSet (i : B) (x : W) : Finset W :=
  (lowerFinset cs x).filter fun z => cs.length (cs.simple i * z) < cs.length z

/-- Subtract this combination to remove the constant terms in a simple ascent. -/
def correction (i : B) (x : W) (f : Regular W) (F : W → Regular W) : Regular W :=
  ∑ z ∈ descentSet cs i x, (f z).coeff 1 • F z

end BMSZ.Counting.Hecke
