import CombUnipotent.Theory.WavefrontColumnEvaluation

/-! # Every compact kernel column is a vector in the chosen section space -/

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
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)
    (hp : ∀ x, Continuous (fun g ↦ π g x))

include hp in
theorem columns (f : d.target.test) (hl : LeftSmooth f.val) :
    ∃ T : U.native.K → E → Y.X, (∀ t x h, Frechet.Represents (onFlag u d μ)
      (vector (onP u π ψ hπ hψ) f.val t.val x h) (V.ev h (T t x))) ∧
      ∀ k t x L, smoothKernel u d μ π ψ hπ hψ f k t x L = L (V.ev k.val (T t x)) := by
  choose T hT using fun (t : U.native.K) x ↦ realized u d μ π ψ hπ hψ V hp f hl t.val x
  exact ⟨T,hT,fun k t x L ↦ (entry_kernel u d μ π ψ hπ hψ f k t x L (hT t x k.val)).symm⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
