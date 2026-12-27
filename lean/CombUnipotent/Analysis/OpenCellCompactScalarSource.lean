import CombUnipotent.Analysis.OpenCellCompactScalarPair

/-! # Compact multiplicities for the full ambient group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K H U V : Type*} [Group H] [TopologicalSpace K] [Group K]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {i : K →* H} {π : H →* (U →L[ℂ] U)} {σ : H → V →L[ℂ] V} {B : Pairing U V}
  {l : U →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}

theorem scalar_finite (hl : Function.Injective l)
    (ht : ∀ k x, l (π (i k) x) 1 = l x k) :
    QuotientDual.FiniteMultiplicity i π := by
  intro S hS _ hs
  let e := ((ContinuousMap.evalCLM ℂ (1 : K)).comp l).toLinearMap
  let L : homSpace i π S →ₗ[ℂ] Module.Dual ℂ S :=
    ⟨⟨fun A ↦ e.comp A.val,fun _ _ ↦ by ext; simp⟩,fun _ _ ↦ by ext; simp⟩
  refine FiniteDimensional.of_injective L (fun A B h ↦ ?_)
  apply Subtype.ext
  ext f
  apply hl
  apply ContinuousMap.ext
  intro k
  let g : S := ⟨_,hs k _ f.prop⟩
  have h₁ := A.prop k f g (fun _ ↦ rfl)
  have h₂ := B.prop k f g (fun _ ↦ rfl)
  rw [← ht k (A.val f),← ht k (B.val f),← h₁,← h₂]
  exact congrArg (fun q : Module.Dual ℂ S ↦ q g) h

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [IsTopologicalGroup K]
  [PolynormableSpace ℂ U] [FirstCountableTopology U] [CompleteSpace U]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]

theorem scalar_source
    (h : ∀ x y, B x y = ∫ k, l x k * r y k ∂dk)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (h₁ : Opposite l r) (h₂ : Opposite r l)
    (ha : ∀ g x y, (∫ k, l (π g x) k * r y k ∂dk) =
      ∫ k, l x k * r (σ g⁻¹ y) k ∂dk)
    (ht : ∀ k x, l (π (i k) x) 1 = l x k)
    (hπ : ∀ x, Continuous fun k ↦ π (i k) x)
    (hσ : ∀ x, Continuous fun k ↦ σ (i k) x)
    (ho : ∀ x, σ (i 1) x = x) :
    CompactSource dk i π σ B := by
  have b := scalar_paired h hl hr h₁ h₂ (π := π) (σ := σ) ha
  have hi (x) : Continuous (fun k ↦ π (i k)⁻¹ x) := by
    simpa only [Function.comp_def,map_inv] using (hπ x).comp continuous_inv
  exact ⟨CompactPair.of_complete b hσ ho,
    finite_rank i π b (scalar_finite hl ht) hi (accepts_compact hi),hi⟩

end Compact
end BMSZ.Analysis.OpenCell
