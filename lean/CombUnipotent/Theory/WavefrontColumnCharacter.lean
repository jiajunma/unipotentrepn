import CombUnipotent.Theory.WavefrontColumnTrace

/-! # The compact-bifinite character formula without a smoothing-kernel hypothesis -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (d : TraceTests u) (μ : ProductMeasure u d)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [SeparatingDual ℂ E] [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)
    (hp : ∀ x, Continuous (fun g ↦ π g x))
    (hy : ∀ y, Continuous (fun g ↦ Y.τ g y))

include hp hy V in
theorem bifinite_formula (ha : Admissible U.native.K (sectionAction Y))
    (ts : FiniteRule μ.dl d.source (inducing u π ψ hπ hψ))
    (tr : FiniteRule U.dg d.target (sectionAction Y))
    (f : d.target.test) (hl : LeftSmooth f.val) (hb : Bifinite U.native.K f.val) :
    d.target.trace (sectionAction Y) f =
      d.source.trace (inducing u π ψ hπ hψ) (d.constant u f) := by
  obtain ⟨D,hw⟩ := finite u d μ π ψ hπ hψ V hp ha f hl hb
  exact (on_target u d μ π ψ hπ hψ V hy f D hw tr).trans
    ((same_trace U.dk (compactEval u π ψ V hπ hψ hy) D).trans
      (on_source u d μ π ψ hπ hψ V hp hy f D hw ts).symm)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
