import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzSpaces

/-! # Normalized Schwartz induction on the open orbit -/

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

set_option maxHeartbeats 1000000 in
/-- The open-cell averaging map in the scalar Schwartz induction model.
Use the same criterion for the dual data in Construction, Lemma 7.6. -/
theorem schwartz_average
    (P₀ : Blocks A B ι η) (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ)
    (hF : Induced M B η ds θ) (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (ev : H → F →L[ℂ] ℂ) (hv : ∀ y f, ev y f = M.value f y)
    (J : I₀ → MatrixTest M X₀ Z) (hy : ∀ i, Continuous (J i).base)
    (hJ : WithSeminorms (fun i ↦ (J i).test)) (hi : IsProperMap ι)
    (hρ : Moderate A ρ) (hχ : ∀ g, χ g * χ g = 1)
    (hδ : ∀ w, Continuous (fun g ↦ M.δ g w))
    (pr : H → Y₀) (hpr : Continuous pr) (P : Bundle pr I V)
    (Q : Cosets P η θ) (C : SmoothCharts P B q) (himage : CompactImage ds η θ q ev)
    (hk : Continuous κ) (hn : ∀ g s, ∃ t, ι g * η s = η t * ι g)
    (hκ : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖)
    (h₁ : ∀ z, ‖P₀.p z‖ ≤ ‖z‖) (h₂ : ∀ u, ‖P₀.j u‖ ≤ ‖u‖)
    (sep : ∀ f g, (∀ y, ev y f = ev y g) → f = g)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (hl : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = pr (ι (g z)⁻¹ * κ (x z))) ∧ ContDiff ℝ ∞ (A ∘ g)) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  have ho (i z) : ∃ g k, pr (P.lift i z) = pr (ι g⁻¹ * κ k) := by
    obtain ⟨g,x,h,_⟩ := hl i
    exact ⟨_,_,h z⟩
  obtain ⟨a,O,h₀,hL,hR⟩ := Q.orbit hpr hi.continuous hk hn ho
  have hb := baire P
  have hg := Packing.locallyCompact (hp.comp hi)
  refine induced_average P₀ hp he hθ hc hF ha ev hv J hy hJ hi (P₀.continuous hp hi.continuous)
    hρ hχ hδ pr (fun g y ↦ by rw [ha]; exact hL g y) (stdOrthonormalBasis ℝ U)
    O P P₀.mul ?_ sep (himage.contains Q C hp he) hs
    (fun w ↦ Q.transition _ (heq w)) ?_
  · intro g k h
    rw [h₀,← hL,← hR,mul_one,one_mul] at h
    exact Q.stabilizer P₀ hn h₁ h₂ hκ h
  · intro i
    obtain ⟨g,x,h,hu⟩ := hl i
    refine ⟨g,x,fun z ↦ ?_,hu⟩
    rw [h₀,← hR,one_mul,← hL,h]

end BMSZ.Analysis.OpenCell.Induction
