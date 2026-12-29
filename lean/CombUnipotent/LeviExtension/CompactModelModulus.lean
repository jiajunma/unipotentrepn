import CombUnipotent.LeviExtension.CompactModelBasic
import CombUnipotent.LeviExtension.CompactModelOverlap

/-! # Triviality of the normalized modulus on the whole overlap -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

theorem modulus_on_compact {L : Type} [Group L] [TopologicalSpace L] [CompactSpace L]
    (φ : L →* ℝ) (hc : Continuous φ) (hp : ∀ l, 0 < φ l) (h : L) : φ h = 1 := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hbound (x : L) : φ x ≤ 1 := by
    have hx : φ (x*a) ≤ φ a := ha (Set.mem_univ (x*a))
    rw [map_mul] at hx
    exact (mul_le_iff_le_one_left (hp a)).mp hx
  refine le_antisymm (hbound h) ?_
  calc
    (1 : ℝ) = φ (h*h⁻¹) := by simp
    _ = φ h * φ h⁻¹ := map_mul _ _ _
    _ ≤ φ h * 1 := mul_le_mul_of_nonneg_left (hbound h⁻¹) (hp h).le
    _ = φ h := mul_one _

/-- A closed parabolic and a continuous positive modulus suffice,
with no connectedness assumption on the compact subgroup. -/
theorem TrivialOverlap.of_continuous [CompactSpace K]
    (hq : IsClosed (Q : Set G)) (hδ : Continuous D.δ) : TrivialOverlap D := by
  let L := Q ⊓ K
  have hl : IsCompact (L : Set G) := (isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace K)).inter_left hq
  have : CompactSpace L := isCompact_iff_compactSpace.mp hl
  let i : L →* Q := Subgroup.inclusion (show L ≤ Q from inf_le_left)
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  intro p k e
  let u : L := ⟨p, p.prop, by rw [e]; exact k.prop⟩
  exact modulus_on_compact (D.δ.comp i) (hδ.comp hi) (fun x ↦ D.positive (i x)) u

end BMSZ.Theory.LeviExtension
