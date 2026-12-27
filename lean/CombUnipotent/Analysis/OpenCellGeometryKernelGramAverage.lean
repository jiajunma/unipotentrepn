import CombUnipotent.Analysis.OpenCellGeometryKernelGramRadius

/-! # The open-cell average from a set-theoretic parabolic decomposition -/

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

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]

set_option maxHeartbeats 1200000 in
/-- No continuity, measurability or smoothness of choices of factors in
H = S G K₂ is required. Only an ordinary matrix chart is used. -/
theorem flag_average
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
    (F₀ : Gram.Flag P₀ Z₀)
    (hdec : ∀ h, ∃ g k s, h = η s * (ι g⁻¹ * κ k)) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  have ho (i z) : ∃ g k, pr (P.lift i z) = pr (ι g⁻¹ * κ k) := by
    obtain ⟨g,k,s,h⟩ := hdec (P.lift i z)
    exact ⟨g,k,(Q.quotient _ _).mpr ⟨s,h⟩⟩
  obtain ⟨a,O,h₀,hL,hR⟩ := Q.orbit hpr hi.continuous hk hn ho
  have := baire P
  have := Packing.locallyCompact (hp.comp hi)
  have hk₀ (g k) (h : a g O.o = O.b k O.o) :
      ∃ L : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = L u := by
    rw [h₀,← hL,← hR,mul_one,one_mul] at h
    exact Q.stabilizer P₀ hn h₁ h₂ hκ h
  obtain ⟨ev,hv⟩ := Y.points hp he hθ hc
  have sep (f g) (h : ∀ y, ev y f = ev y g) : f = g :=
    Y.separate (funext (fun y ↦ (hv y f).symm.trans ((h y).trans (hv y g))))
  have hin := (Y.compactImage hv).contains Q C hp he
  have hA := P₀.continuous hp hi.continuous
  obtain ⟨R⟩ := rapid_of_induced (μ := μ) P₀ hp he hθ hc Y.induced ha ev hv J hy hJ hi hA hρ
    (quadratic_unitary _ hχ)
  let : (uniformity W).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace W := UniformSpace.pseudoMetricSpace W
  have : UniformContinuousConstSMul ℂ W :=
    ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ W).uniformContinuous⟩
  obtain ⟨ξ⟩ := extension_of_rapid R hδ
  let o := stdOrthonormalBasis ℝ U
  have ht := P₀.proper hp hi ((continuous_radius o).comp hA) (fun g ↦ norm_le_radius o (A g))
  refine ⟨ξ,ξ.open_of_atlas pr (fun g y ↦ by rw [ha]; exact hL g y)
    (O.slice o P₀.mul hk₀) ht ev hv (P.atlas ev sep hin) ?_ ?_⟩
  · intro w
    exact ⟨fun i ↦ Kernel.weak_smooth_continuous (hs w i.1),fun i ↦ hs w i.1,
      P.transition_eval sep hin (fun y ↦ M.fib.ev y w.val) (Q.transition _ (heq w))⟩
  · intro i
    choose g k h using fun z ↦ hdec (P.lift i.1 z)
    refine ⟨g,k,fun z ↦ ?_,F₀.smooth_radius o hκ h₁ h₂ (C.lift i.1) h⟩
    change pr (P.lift i.1 z) = a (g z) (O.b (k z) O.o)
    rw [h₀,← hR,one_mul,← hL]
    exact (Q.quotient _ _).mpr (h z)

end BMSZ.Analysis.OpenCell.Induction
