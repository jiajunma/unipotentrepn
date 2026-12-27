import CombUnipotent.Analysis.OpenCellFrechetPairing

/-!
# Continuous sections in Lemma 7.6

Joint continuity supplies the measurability required in the integral
identity. Both averages are continuous in the compact variable.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory MeasureTheory.Measure

variable {G X E F : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X]
  [OpensMeasurableSpace G] [OpensMeasurableSpace X]
  [SecondCountableTopology G] [SecondCountableTopology X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [CompleteSpace F]
  {χ : G →* ℂ} {f f' : G → X → ℂ} {u : G → E} {v : G → F}
  {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}
  {μ : Measure G} {ν : Measure X} [SigmaFinite μ] [IsFiniteMeasure ν]
  [MeasurableMul₂ G] [MeasurableInv G] [IsMulLeftInvariant μ] [IsInvInvariant μ]

theorem continuous_pairing (hχ : ∀ g, χ g * χ g = 1) (hc : Continuous χ)
    (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (hu : Continuous u) (hv : Continuous v)
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2))
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hl : Dominated μ (weighted χ f u)) (hr : Dominated μ (weighted χ f' v))
    {P : G → ℂ} (hp : ∀ᵐ g ∂μ, P g = sectionPair χ f f' μ ν g) :
    Continuous hl.average ∧ Continuous hr.average ∧
    Integrable (original χ f f' (fun x y ↦ B x y) u v) (μ.prod (ν.prod μ)) ∧
    Integrable (fun g ↦ B (u g) (v 1) * P g) μ ∧
    Integrable (fun x ↦ B (hl.average x) (hr.average x)) ν ∧
    (∫ g, B (u g) (v 1) * P g ∂μ) = ∫ x, B (hl.average x) (hr.average x) ∂ν := by
  have h₁ := weighted_continuous hc hf hu
  have h₂ := weighted_continuous hc hf' hv
  have hm : Continuous (paired χ f f' (fun x y ↦ B x y) u v) := by
    rw [funext (paired_eq χ f f' u v B)]
    exact hB.comp ((h₁.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).prodMk
      (h₂.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
  exact ⟨hl.continuous fun _ ↦ h₁.comp (continuous_const.prodMk continuous_id),
    hr.continuous fun _ ↦ h₂.comp (continuous_const.prodMk continuous_id),
    xi_pairing hχ hB hi hm.stronglyMeasurable.aestronglyMeasurable hl hr hp⟩

end BMSZ.Analysis.OpenCell.Frechet
