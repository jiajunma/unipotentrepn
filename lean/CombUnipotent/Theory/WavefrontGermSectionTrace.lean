import CombUnipotent.Theory.WavefrontGermSingleTrace

/-! # The trace of the convolution on the actual section space -/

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

theorem target_trace (tr : TraceRule U.dg d.target (sectionAction Y))
    (f : d.target.test) (D : KernelSeries U.native.K E Y.X)
    (h : Expands (compactEval u π ψ V hπ hψ hy) D (smoothKernel u d μ π ψ hπ hψ f)) :
    d.target.trace (sectionAction Y) f =
      ∑' i, D.a i * compactDual (compactEval u π ψ V hπ hψ hy) D U.dk i (D.v i) := by
  let C := compactEval u π ψ V hπ hψ hy
  let S : Set (Y.X →L[ℂ] ℂ) :=
    {L | ∃ (k : U.native.K) (l : E →L[ℂ] ℂ), l.comp (V.ev k.val) = L}
  apply tr f D.a D.v (compactDual C D U.dk) (target_nuclear C D U.dk) S
  · intro y hy'
    apply C.separate
    intro k
    by_contra ne
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) ne
    exact hL (hy' (L.comp (V.ev k.val)) ⟨k,L,rfl⟩)
  rintro y _ ⟨k,L,rfl⟩
  have hs := kernel_action C D U.dk h y k L
  change HasSum _ (∫ t : U.native.K,
    smoothKernel u d μ π ψ hπ hψ f k t (V.ev t.val y) L ∂U.dk) at hs
  rw [← target_integral u d μ π ψ hπ hψ V f y k L] at hs
  exact hs

theorem compact_formula (tr : TraceRule U.dg d.target (sectionAction Y))
    (ts : TraceRule μ.dl d.source (inducing u π ψ hπ hψ))
    (hc : ∀ x L, Continuous (weighted u π ψ hπ hψ x L))
    (f : d.target.test) (D : KernelSeries U.native.K E Y.X)
    (h : Expands (compactEval u π ψ V hπ hψ hy) D (smoothKernel u d μ π ψ hπ hψ f)) :
    d.target.trace (sectionAction Y) f =
      d.source.trace (inducing u π ψ hπ hψ) (d.constant u f) := by
  rw [target_trace u d μ π ψ hπ hψ V hy tr f D h,
    source_trace u d μ π ψ hπ hψ V hy ts hc f D h]
  exact paired_diagonals _ D U.dk

end BMSZ.Theory.WavefrontRow.Incidence.Germs
