import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzImage

/-! # Lemma 7.6 from the quotient model of Schwartz induction -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

open Packing
open ContDiff

variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀] [CompactSpace X₀]
  {Z : Type} [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {X Y₀ I : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable [Group X] [IsTopologicalGroup X] [ds.IsOpenPosMeasure] [T2Space H]
  [FiniteDimensional ℝ U]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [ContinuousSMul ℂ L] [CompleteSpace L] [FirstCountableTopology L] [T2Space F]

set_option maxHeartbeats 1000000 in
/-- The open-cell averaging map in the scalar Schwartz induction model.
Use the same criterion for the dual data in Construction, Lemma 7.6. -/
theorem source_average
    (P₀ : Blocks A B ι η) (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ)
    (Y : Source L B η ds θ q M.value) (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (J : I₀ → MatrixTest M X₀ Z) (hy : ∀ i, Continuous (J i).base)
    (hJ : WithSeminorms (fun i ↦ (J i).test)) (hi : IsProperMap ι)
    (hρ : Moderate A ρ) (hχ : ∀ g, χ g * χ g = 1)
    (hδ : ∀ w, Continuous (fun g ↦ M.δ g w))
    (pr : H → Y₀) (hpr : Continuous pr) (P : Bundle pr I V)
    (Q : Cosets P η θ) (C : SmoothCharts P B q)
    (hk : Continuous κ) (hn : ∀ g s, ∃ t, ι g * η s = η t * ι g)
    (hκ : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖)
    (h₁ : ∀ z, ‖P₀.p z‖ ≤ ‖z‖) (h₂ : ∀ u, ‖P₀.j u‖ ≤ ‖u‖)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (hl : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = pr (ι (g z)⁻¹ * κ (x z))) ∧ ContDiff ℝ ∞ (A ∘ g)) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  obtain ⟨ev,hv⟩ := Y.points hp he hθ hc
  refine schwartz_average P₀ hp he hθ hc Y.induced ha ev hv J hy hJ hi hρ hχ hδ
    pr hpr P Q C (Y.compactImage hv) hk hn hκ h₁ h₂ ?_ hs heq hl
  intro f g h
  exact Y.separate (funext (fun y ↦ (hv y f).symm.trans ((h y).trans (hv y g))))

end BMSZ.Analysis.OpenCell.Induction
