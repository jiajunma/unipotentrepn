import CombUnipotent.KazhdanLusztig.Hecke
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The normalized regular representation in Counting H1

Use the normalized left and right actions in the OpenAI library. Its
scalar parameter is the linear coefficient in the quadratic relation.
The bar in H1 also inverts the variable of each input coefficient.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable {W' : Type v'} [Group W']

/-- The integral Laurent coefficient ring of H1. -/
abbrev Scalars := LaurentPolynomial ℤ

/-- The coefficient on a descent in H1. -/
def parameter : Scalars := T (-1) - T 1

/-- The regular module with standard basis indexed by the group. -/
abbrev Regular (W : Type*) := OAI.KLInvariance.Hecke.Space W Scalars

/-- The vector indexed by an element of the Coxeter group. -/
def standard (w : W) : Regular W := OAI.KLInvariance.Hecke.basis w

/-- Left multiplication by a simple generator in H1. -/
def actLeft (cs : CoxeterSystem M W) (i : B) : Module.End Scalars (Regular W) :=
  OAI.KLInvariance.Hecke.left cs parameter i

/-- Right multiplication by a simple generator in H1. -/
def actRight (cs : CoxeterSystem M W) (i : B) : Module.End Scalars (Regular W) :=
  OAI.KLInvariance.Hecke.right cs parameter i

/-- Invert the Laurent variable coefficient by coefficient. -/
def invertCoeffs (v : Regular W) : Regular W :=
  Finsupp.mapRange (LaurentPolynomial.invert (R := ℤ)) (map_zero _) v

/-- Semilinear bar, using the inverse columns of the regular representation. -/
def bar (cs : CoxeterSystem M W) (v : Regular W) : Regular W :=
  OAI.KLInvariance.Hecke.barLinear cs parameter (invertCoeffs v)

/-- Transport the basis by the group isomorphism in F3. -/
def transport (e : W ≃* W') : Regular W ≃ₗ[Scalars] Regular W' :=
  Finsupp.domLCongr e.toEquiv

/-- Invert the indices in the regular module and leave every scalar fixed. -/
def invertIndex (W : Type v) [Group W] : Regular W ≃ₗ[Scalars] Regular W :=
  Finsupp.domLCongr (Equiv.inv W)

/-- The two polynomial families on the original set of indices. -/
def pullFamilies (e : W ≃* W') (F : PolynomialFamilies W') : PolynomialFamilies W :=
  (fun x y => F.1 (e x) (e y), fun x y => F.2 (e x) (e y))

end BMSZ.Counting.Hecke
