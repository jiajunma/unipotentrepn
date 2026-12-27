import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzUniform

/-! # Scalar Schwartz induction supplies the estimates on all right jets -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

open Packing
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {S : Type*} [Group S] {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I X : Type*} [TopologicalSpace X] [CompactSpace X]
  {Z : Type} [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ}

/-- The scalar induction is given by normalized averaging of Schwartz functions
on H. This only records their continuity and polynomially weighted bounds. -/
def Induced (M : Model H H F W χ ρ) (B : H →* (D →L[ℝ] D))
    (η : S →* H) (ds : Measure S) (θ : S → ℂ) : Prop :=
  ∀ f, ∃ u, Continuous u ∧ Decays B u ∧ ∀ y, M.value f y = average ds η θ u y

variable [CompleteSpace F] [FirstCountableTopology F] [PolynormableSpace ℂ F]

theorem MatrixTest.decay_of_induced
    (P : Blocks A B ι η) (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ)
    (hF : Induced M B η ds θ) (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (ev : H → F →L[ℂ] ℂ) (hv : ∀ y f, ev y f = M.value f y)
    (T : I → MatrixTest M X Z) (hy : ∀ i, Continuous (T i).base) (s : Finset I) :
    ∃ u : G → F → ℝ, (∀ g f, 0 ≤ u g f) ∧
      (∀ i ∈ s, ∀ g x f, ‖M.value ((T i).L f) (M.a g ((T i).base x))‖ ≤ u g f) ∧
      ∀ n : ℕ, ∃ p : Seminorm ℂ F, Continuous p ∧
        ∀ g f, u g f ≤ p f * (height A g ^ n)⁻¹ := by
  let L (i g x) := (ev (M.a g ((T i).base x))).comp (T i).L
  have hl (i g x f) : L i g x f = M.value ((T i).L f) (M.a g ((T i).base x)) := hv _ _
  have h (i) (n : ℕ) (f) : ∃ C : ℝ, ∀ g x, height A g ^ n * ‖L i g x f‖ ≤ C := by
    obtain ⟨u,hu,hv,ht⟩ := hF ((T i).L f)
    obtain ⟨C,hC⟩ := P.average_bound (ds := ds) hp he hθ hc hv hu (hy i) n
    exact ⟨C,fun g x ↦ by rw [hl,ha,ht]; exact (hC g x).2⟩
  have := frechet_baire F
  simpa only [hl] using simultaneous h s

end BMSZ.Analysis.OpenCell.Induction
