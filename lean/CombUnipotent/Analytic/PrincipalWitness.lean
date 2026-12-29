import CombUnipotent.Analytic.Comparison

/-! # The geometric hypotheses for changing principal triple -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L]

/-- The geometric uniqueness condition on the principal orbit. Minimality compares the
centralizer dimensions of raising elements of triples. This condition asserts neither
existence of a triple nor analytic evenness. -/
def UniquePrincipal (D : ExpData G L) : Prop :=
  ∀ p u v q x y : L, Triple p u v → Triple q x y →
    MinimalCentralizer u → MinimalCentralizer x → x ∈ adjointOrbit D u

/-- The principal triple with the two separate properties used for the comparison. -/
def PrincipalWitness (p u v : L) : Prop :=
  Triple p u v ∧ PrincipalGenerators p ∧ MinimalCentralizer u

end BMSZ.Counting.Analytic
