import CombUnipotent.Analytic.Data

/-! # Orbit predicates with explicit triples -/

noncomputable section

namespace BMSZ.Counting.Analytic
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L]

/-- A specified triple represents the entire orbit O, including the zero orbit. -/
def Represents (D : ExpData G L) (O : Set L) (h e f : L) : Prop :=
  Triple h e f ∧ O = adjointOrbit D e

/-- Ordinary evenness of a nilpotent orbit. Existence of a triple is explicit. -/
def EvenOrbit (D : ExpData G L) (O : Set L) : Prop :=
  ∃ h e f, Represents D O h e f ∧ EvenWeights h

/-- Counting v4, Definition 2.4(b) at the level of orbits. -/
def AnalyticOrbit (D : ExpData G L) (p : L) (O : Set L) : Prop :=
  ∃ h e f, Represents D O h e f ∧ AnalyticallyEven D p h

end BMSZ.Counting.Analytic
