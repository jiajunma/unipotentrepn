import CombUnipotent.Analytic.Exponential
import CombUnipotent.Analytic.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Analytic integrality and the adjoint exponential in a complex group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

/-- A complex Lie algebra with a compatible normed vector space structure.
Finite dimensionality is imposed separately. -/
class ComplexLie (L : Type*) extends NormedAddCommGroup L, LieRing L,
    NormedSpace ℂ L, LieAlgebra ℂ L

/-- The structural data of an adjoint action and its exponential. The chart conditions
state local injectivity at zero and that exponentials cover a neighborhood of the identity.
No claims about neutral elements or the center are part of these data. -/
structure ExpData (G : Type*) [Group G] [TopologicalSpace G]
    (L : Type*) [ComplexLie L] [FiniteDimensional ℂ L] where
  adj : G →* (L ≃ₗ[ℂ] L)
  bracket (g : G) (x y : L) : adj g ⁅x, y⁆ = ⁅adj g x, adj g y⁆
  exp : L → G
  continuous_exp : Continuous exp
  exp_zero : exp 0 = 1
  chart : ∃ U ∈ 𝓝 (0 : L), Set.InjOn exp U
  full : Set.range exp ∈ 𝓝 (1 : G)
  conjugate (g : G) (x : L) : exp (adj g x) = g * exp x * g⁻¹
  adj_exp (x v : L) : adj (exp x) v =
    NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L]

/-- The argument of the principal exponential in Counting v4, p. 6. -/
def neutralExp (D : ExpData G L) (h : L) : G :=
  D.exp ((π * Complex.I : ℂ) • h)

/-- Adjoint semisimplicity as spanning by weight spaces. -/
def SemisimpleElement (a : L) : Prop :=
  Submodule.span ℂ (weights a) = ⊤

/-- Definition 2.4(a), relative to the principal neutral element p. -/
def AnalyticallyIntegral (D : ExpData G L) (p a : L) : Prop :=
  SemisimpleElement a ∧ D.exp ((2 * π * Complex.I : ℂ) • a) = neutralExp D p

/-- Definition 2.4(b) for a specified neutral element. -/
def AnalyticallyEven (D : ExpData G L) (p h : L) : Prop :=
  AnalyticallyIntegral D p ((2 : ℂ)⁻¹ • h)

/-- The adjoint orbit of the actual raising element. -/
def adjointOrbit (D : ExpData G L) (e : L) : Set L :=
  Set.range (fun g : G => D.adj g e)

/-- The generating-space criterion supplied by a principal grading.
The three weights here suffice for a Cartan and all positive and negative simple root spaces. -/
def PrincipalGenerators (p : L) : Prop :=
  LieSubalgebra.lieSpan ℂ L {v | ⁅p, v⁆ = 0 ∨ ⁅p, v⁆ = (2 : ℂ) • v ∨
    ⁅p, v⁆ = (-2 : ℂ) • v} = ⊤

end BMSZ.Counting.Analytic
