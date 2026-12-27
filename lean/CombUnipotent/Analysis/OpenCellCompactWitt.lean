import CombUnipotent.Analysis.OpenCellCompactSaturated

/-! # All smooth equivariant sections are realized in the matrix presentation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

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

omit [TopologicalSpace S] [IsTopologicalGroup S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [MeasurableMul S] [FirstCountableTopology W]
  [T2Space H] [T2Space F] in
set_option maxHeartbeats 1400000 in
theorem saturated_of_extension (d : Extension μ M) (P₀ : Blocks A B ι η)
    (hp : IsProperMap (graph B)) (hi : IsProperMap ι)
    (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (ev : H → F →L[ℂ] ℂ) (hv : ∀ y f, ev y f = M.value f y)
    (sep : ∀ f g, (∀ y, ev y f = ev y g) → f = g)
    (pr : H → Y₀) (hpr : Continuous pr) (P : Bundle pr I V)
    (Q : Cosets P η θ) (hin : P.Contains ev)
    (hB : ∀ i, ContDiff ℝ ∞ (graph B ∘ P.lift i))
    (hk : Continuous κ) (hn : ∀ g s, ∃ t, ι g * η s = η t * ι g)
    (hκ : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖)
    (h₁ : ∀ z, ‖P₀.p z‖ ≤ ‖z‖) (h₂ : ∀ u, ‖P₀.j u‖ ≤ ‖u‖)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (F₀ : Gram.Flag P₀ Z₀)
    (hdec : ∀ h, ∃ g k s, h = η s * (ι g⁻¹ * κ k)) :

    Saturated d P η θ := by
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

  have hA := P₀.continuous hp hi.continuous
  let o := stdOrthonormalBasis ℝ U
  have ht := P₀.proper hp hi ((continuous_radius o).comp hA) (fun g ↦ norm_le_radius o (A g))

  constructor
  · intro w
    refine ⟨hs w,heq w,fun g y ↦ ?_⟩
    rw [← M.fib.action,w.prop]
  intro s hs'
  apply prescribe d pr (fun g y ↦ by rw [ha]; exact hL g y)
    (O.slice o P₀.mul hk₀) ht ev hv (P.atlas ev sep hin) _ _ hs'.equivariant
  · intro i
    choose g k h using fun z ↦ hdec (P.lift i.1 z)
    refine ⟨g,k,fun z ↦ ?_,F₀.smooth_radius o hκ h₁ h₂ (hB i.1) h⟩
    change pr (P.lift i.1 z) = a (g z) (O.b (k z) O.o)
    rw [h₀,← hR,one_mul,← hL]
    exact (Q.quotient _ _).mpr (h z)
  · exact ⟨fun i ↦ Kernel.weak_smooth_continuous (hs'.smooth i.1),fun i ↦ hs'.smooth i.1,
      P.transition_eval sep hin s (Q.transition _ hs'.character)⟩
end Compact
end BMSZ.Analysis.OpenCell
