import CombUnipotent.LeviExtension.InducedInverseModel
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Real difference quotient in a topological complex module with specified base value. -/
def sectionSlope {V : Type} [AddCommGroup V] [Module ℂ V] (f : ℝ → V) (v : V) (t : ℝ) : V :=
  (t : ℂ)⁻¹ • (f t - v)

/-- The derivative limit along nonzero real arguments, based at v. -/
def sectionJet {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (f : ℝ → V) (v u : V) : Prop :=
  Tendsto (sectionSlope f v) (𝓝[≠] (0 : ℝ)) (𝓝 u)

/-- Evaluation at the inverse argument in the prescribed normalized realization. -/
def invertedValue (S : Sections D X Y) (k : K) : Y.V →L[ℂ] X.V :=
  (ContinuousMap.evalCLM ℂ ((k : G)⁻¹)).comp S.realize

end BMSZ.Theory.LeviExtension
