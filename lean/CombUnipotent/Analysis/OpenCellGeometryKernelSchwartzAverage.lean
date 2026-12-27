import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzRapid

/-! # The averaging map on sections induced from a closed subgroup -/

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
  [NormedAddCommGroup D] [NormedSpace ℝ D]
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
  {a : G → Y₀ → Y₀}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable [Group X] [IsTopologicalGroup X] [SigmaCompactSpace G] [BaireSpace Y₀]
  {Λ : Type*} [Fintype Λ]

set_option maxHeartbeats 800000 in
/-- Averaging in the scalar Schwartz induction model. The proof uses no
ambient extension of scalar functions, Cartan formula, or kernel theorem. -/
theorem induced_average
    (P₀ : Blocks A B ι η) (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ)
    (hF : Induced M B η ds θ) (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (ev : H → F →L[ℂ] ℂ) (hv : ∀ y f, ev y f = M.value f y)
    (J : I₀ → MatrixTest M X₀ Z) (hy : ∀ i, Continuous (J i).base)
    (hJ : WithSeminorms (fun i ↦ (J i).test)) (hi : IsProperMap ι) (hA : Continuous A)
    (hρ : Moderate A ρ) (hχ : ∀ g, χ g * χ g = 1)
    (hδ : ∀ w, Continuous (fun g ↦ M.δ g w))
    (pr : H → Y₀) (hpr : ∀ g y, pr (M.a g y) = a g (pr y))
    (o : OrthonormalBasis Λ ℝ U)
    (O : Orbit a X) (P : Kernel.Bundle pr I V)
    (hm : ∀ g h u, A (g*h) u = A g (A h u))
    (hk₀ : ∀ g k, a g O.o = O.b k O.o → ∃ L : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = L u)
    (sep : ∀ f g, (∀ y, ev y f = ev y g) → f = g) (hin : P.Contains ev)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) x y, pr x = pr y →
      M.fib.ev x w.val = P.C x y • M.fib.ev y w.val)
    (hl : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = a (g z) (O.b (x z) O.o)) ∧ ContDiff ℝ ∞ (A ∘ g)) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  obtain ⟨R⟩ := rapid_of_induced (μ := μ) P₀ hp he hθ hc hF ha ev hv J hy hJ hi hA hρ
    (quadratic_unitary _ hχ)
  let : (uniformity W).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace W := UniformSpace.pseudoMetricSpace W
  have : UniformContinuousConstSMul ℂ W :=
    ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ W).uniformContinuous⟩
  obtain ⟨ξ⟩ := extension_of_rapid R hδ
  have ht := P₀.proper hp hi ((continuous_radius o).comp hA) (fun g ↦ norm_le_radius o (A g))
  refine ⟨ξ,ξ.open_of_atlas pr hpr (O.slice o hm hk₀) ht ev hv (P.atlas ev sep hin) ?_ ?_⟩
  · intro w
    exact ⟨fun i ↦ Kernel.weak_smooth_continuous (hs w i.1),fun i ↦ hs w i.1,
      P.transition_eval sep hin _ (heq w)⟩
  · intro i
    obtain ⟨g,x,h₁,h₂⟩ := hl i.1
    exact ⟨g,x,h₁,(smooth_radius o).comp h₂⟩

end BMSZ.Analysis.OpenCell.Induction
