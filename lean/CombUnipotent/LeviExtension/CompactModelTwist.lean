import CombUnipotent.LeviExtension.CompactModelCharacter

/-! # The size estimate and the infinitesimal diagonal factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Symplectic

/-- Twisting by the actual unitary character leaves the matrix height
estimate unchanged, with the same seminorm and exponent. -/
theorem chart_twist_moderate {G : Type} [Group G] [TopologicalSpace G]
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E]
    (γ : UnitaryCharacter G) (π : G →* (E →L[ℂ] E))
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : G → U →L[ℝ] U} (h : Induction.Moderate A π) :
    Induction.Moderate A (⇑(γ.twist π)) := by
  intro p hp
  obtain ⟨n,q,hq,hb⟩ := h p hp
  refine ⟨n,q,hq,fun g x ↦ ?_⟩
  change p (γ.val g • π g x) ≤ _
  simpa only [map_smul_eq_mul,γ.unit,one_mul] using hb g x

/-- The quadratic restriction has no Lie contribution, including on
the covering group. -/
theorem chart_twist_direction {G : Type} [Group G] [TopologicalSpace G]
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E]
    (γ : UnitaryCharacter G) (π : G →* (E →L[ℂ] E))
    (hγ : ∀ g, γ.val g ^ 2 = 1)
    {d : ℝ → G} (hd : Direction d) (t : ℝ) :
    γ.twist π (d t) = π (d t) := by
  change γ.val (d t) • π (d t) = _
  rw [chart_diagonal_direction γ.val hγ hd,one_smul]

end BMSZ.Theory.LeviExtension
