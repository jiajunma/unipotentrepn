import CombUnipotent.Analysis.OpenCellGeometryKernelGramWitt

/-! # Lemma 7.6 in the Witt decomposition of (7.9)–(7.11) -/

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
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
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

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]

set_option maxHeartbeats 1200000 in
/-- No continuity, measurability or smoothness of choices of factors in
H = S G K₂ is required. Only an ordinary matrix chart is used. -/
theorem witt_average
    {Q₀ : Gram.Parabolic ι η κ} (F₀ : Gram.Witt Q₀ A B Z₀)
    (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ)
    (Y : Source L B η ds θ q M.value) (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (J : I₀ → MatrixTest M X₀ Z) (hy : ∀ i, Continuous (J i).base)
    (hJ : WithSeminorms (fun i ↦ (J i).test)) (hi : IsProperMap ι)
    (hρ : Moderate A ρ) (hχ : ∀ g, χ g * χ g = 1)
    (hδ : ∀ w, Continuous (fun g ↦ M.δ g w))
    (pr : H → Y₀) (hpr : Continuous pr) (P : Bundle pr I V)
    (Q : Cosets P η θ) (C : SmoothCharts P B q)
    (hk : Continuous κ)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  exact flag_average F₀.blocks hp he hθ hc Y ha J hy hJ hi hρ hχ hδ pr hpr P Q C hk
    Q₀.normalize F₀.compact (Gram.short_adjoint F₀.j) (fun u ↦ (F₀.j.norm_map u).le)
    hs heq F₀.flag Q₀.factor

end BMSZ.Analysis.OpenCell.Induction
