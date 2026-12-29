import CombUnipotent.Analytic.OrbitCriteria

/-! # Changes of Lie model and the obstruction in Counting v4, Definition 2.4 -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {L M : Type*} [ComplexLie L] [FiniteDimensional ℂ L] [ComplexLie M]
  [FiniteDimensional ℂ M]

/-- Compatibility of a group map and a linear map with two specified exponentials.
No intertwining of adjoint actions is assumed. -/
def ExpCompatible (D : ExpData G L) (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M) : Prop :=
  ∀ x, φ (D.exp x) = E.exp (A x)

/-- The obstruction for a semisimple element in Definition 2.4(a), in this order
even when the reference exponential has not been shown central. -/
def periodDefect (D : ExpData G L) (p x : L) : G :=
  D.exp ((2 * π * Complex.I : ℂ) • x) * (neutralExp D p)⁻¹

/-- Ratio for the two neutral elements in Definition 2.4(b). -/
def neutralDefect (D : ExpData G L) (p h : L) : G :=
  neutralExp D h * (neutralExp D p)⁻¹

/-- The centralizers used to compare a principal element across Lie models. -/
def lieFix (x : L) : Submodule ℂ L := LinearMap.ker (toEnd ℂ L L x)

/-- A geometric characterization to compare choices of principal nilpotent orbit.
The quantifier ranges over raising elements of triples, including zero. -/
def MinimalCentralizer (x : L) : Prop :=
  ∀ h e f : L, Triple h e f → finrank ℂ (lieFix x) ≤ finrank ℂ (lieFix e)

end BMSZ.Counting.Analytic
