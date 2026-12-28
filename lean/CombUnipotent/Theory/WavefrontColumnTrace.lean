import CombUnipotent.Theory.WavefrontColumnContractions

/-! # The trace formula on an actual row with a finite separated kernel -/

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
    (f : d.target.test) (D : FiniteSeries U.native.K E Y.X)
    (hw : ∀ k t x L, smoothKernel u d μ π ψ hπ hψ f k t x L =
      ∑ i, D.b i t * D.d i x * L (V.ev k.val (D.v i)))

include hp hy hw in
theorem on_source (ts : FiniteRule μ.dl d.source (inducing u π ψ hπ hψ)) :
    d.source.trace (inducing u π ψ hπ hψ) (d.constant u f) =
      ∑ i, D.d i (fibre U.dk (compactEval u π ψ V hπ hψ hy) D i) := by
  let C := compactEval u π ψ V hπ hψ hy
  apply ts (d.constant u f) D.J D.finite (fibre U.dk C D) D.d Set.univ
  · change ∀ x : E, (∀ L : E →L[ℂ] ℂ, L ∈ Set.univ → L x = 0) → x = 0
    intro x hx
    by_contra ne
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (V := E) ne
    exact hL (hx L (Set.mem_univ _))
  intro x L _
  exact (source_integral u d μ π ψ hπ hψ f x L
    (weighted_continuous u d μ π ψ hπ hψ hp x L)).trans (diagonal U.dk C D hw x L)

include hy hw in
omit [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] in
theorem on_target (tr : FiniteRule U.dg d.target (sectionAction Y)) :
    d.target.trace (sectionAction Y) f =
      ∑ i, functional U.dk (compactEval u π ψ V hπ hψ hy) D i (D.v i) := by
  let C := compactEval u π ψ V hπ hψ hy
  let S : Set (Y.X →L[ℂ] ℂ) :=
    {L | ∃ (k : U.native.K) (l : E →L[ℂ] ℂ), l.comp (V.ev k.val) = L}
  apply tr f D.J D.finite D.v (functional U.dk C D) S
  · intro y hy'
    apply C.separate
    intro k
    by_contra ne
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) ne
    exact hL (hy' (L.comp (V.ev k.val)) ⟨k,L,rfl⟩)
  rintro y _ ⟨k,L,rfl⟩
  exact (target_integral u d μ π ψ hπ hψ V f y k L).trans (apply_kernel U.dk C D hw y k L)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
