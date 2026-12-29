import CombUnipotent.Analysis.OpenCellCompactJetWeight
import CombUnipotent.Analysis.NativeRallisJetAdjoint

/-! # Uniform bounds on both factors of the small parabolic -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
open Induction Induction.Packing

variable {G H S X : Type} [Group G] [Group H] [Group S] [Group X]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace S]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace X] [CompactSpace X]
  {U D : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {κ : X →* H} {θ : S → ℂ}

theorem bounded_factors (Y : Blocks A B ι η)
    (hA : IsProperMap (graph A)) (hB : Continuous (graph B))
    (hi : Continuous ι) (hk : Continuous κ) (hη : IsProperMap η) (ht : Continuous θ)
    {D₀ : Set H} (hd : IsCompact D₀) (φ : G → ℝ) (hcφ : Continuous φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g s k, η s * (ι g⁻¹ * κ k) ∈ D₀ →
      ‖θ s‖ * φ g⁻¹ ≤ R := by
  let D₁ := (fun z : H × X ↦ z.1 * (κ z.2)⁻¹) '' (D₀ ×ˢ Set.univ)
  have hd₁ : IsCompact D₁ := (hd.prod isCompact_univ).image
    (continuous_fst.mul (hk.comp continuous_snd).inv)
  let c := fun m : D →L[ℝ] D ↦ Y.p.comp (m.comp Y.j)
  let f := fun h ↦ (c (B h⁻¹),Y.J (c (B h⁻¹)))
  have hc : Continuous (fun h ↦ c (B h⁻¹)) :=
    continuous_const.clm_comp (hB.snd.clm_comp continuous_const)
  have hf : Continuous f := hc.prodMk (Y.J.continuous.comp hc)
  let D₂ := graph A ⁻¹' (f '' D₁)
  have hd₂ : IsCompact D₂ := hA.isCompact_preimage (hd₁.image hf)
  let D₃ := η ⁻¹' ((fun z : H × G ↦ z.1 * ι z.2) '' (D₁ ×ˢ D₂))
  have hd₃ : IsCompact D₃ :=
    hη.isCompact_preimage ((hd₁.prod hd₂).image (continuous_fst.mul (hi.comp continuous_snd)))
  have hnorm : Continuous fun g ↦ φ g⁻¹ := hcφ.comp continuous_inv
  have hφ : Continuous fun z : G × S ↦ ‖θ z.2‖ * φ z.1⁻¹ :=
    (ht.comp continuous_snd).norm.mul (hnorm.comp continuous_fst)
  obtain ⟨R,hR⟩ := (hd₂.prod hd₃).bddAbove_image hφ.continuousOn
  refine ⟨max 0 R,le_max_left _ _,fun g s k hk' ↦ ?_⟩
  have h₁ : η s * ι g⁻¹ ∈ D₁ := by
    refine ⟨⟨_,k⟩,⟨hk',Set.mem_univ k⟩,?_⟩
    simp only [mul_assoc,mul_inv_cancel,mul_one]
  have h₂ : g ∈ D₂ := by
    refine ⟨_,h₁,?_⟩
    simp only [f,c,mul_inv_rev,← map_inv ι,← map_inv η,inv_inv,Y.compress,graph,Y.adjoint]
  have h₃ : s ∈ D₃ := by
    refine ⟨⟨_,g⟩,⟨h₁,h₂⟩,?_⟩
    simp only [map_inv,mul_assoc,inv_mul_cancel,mul_one]
  exact le_max_of_le_right (hR ⟨⟨g,s⟩,⟨h₂,h₃⟩,rfl⟩)

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
