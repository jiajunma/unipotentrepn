import CombUnipotent.Theory.WavefrontGermTargetIntegral

/-! # Computing the Levi trace on the normalized constant term -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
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
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)
    (hy : ∀ y, Continuous (fun g ↦ Y.τ g y))

variable [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [SeparatingDual ℂ E]

theorem source_trace (tr : TraceRule μ.dl d.source (inducing u π ψ hπ hψ))
    (hc : ∀ x L, Continuous (weighted u π ψ hπ hψ x L))
    (f : d.target.test) (D : KernelSeries U.native.K E Y.X)
    (h : Expands (compactEval u π ψ V hπ hψ hy) D (smoothKernel u d μ π ψ hπ hψ f)) :
    d.source.trace (inducing u π ψ hπ hψ) (d.constant u f) =
      ∑' i, D.a i * D.d i (mean (compactEval u π ψ V hπ hψ hy) D U.dk i (D.v i)) := by
  let C := compactEval u π ψ V hπ hψ hy
  let v : ℕ → E := fun i ↦ mean C D U.dk i (D.v i)
  apply tr (d.constant u f) D.a v D.d
    (source_nuclear C D U.dk) Set.univ
  · change ∀ x : E, (∀ L : E →L[ℂ] ℂ, L ∈ Set.univ → L x = 0) → x = 0
    intro x hx
    by_contra ne
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (V := E) ne
    exact hL (hx L (Set.mem_univ _))
  intro x L _
  have hs := kernel_diagonal C D U.dk h x L
  rw [← source_integral u d μ π ψ hπ hψ f x L (hc x L)] at hs
  exact hs

end BMSZ.Theory.WavefrontRow.Incidence.Germs
