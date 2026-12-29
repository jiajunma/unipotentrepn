import CombUnipotent.Analysis.NativeRallisJetCost

/-! # The compact supremum norm on an equivariant function space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
open Induction Induction.Packing

variable {H W E X : Type} [Group H] [TopologicalSpace H] [NormalSpace H]
    [ParacompactSpace H] [WeaklyLocallyCompactSpace H]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]

theorem controlled_picture (σ : H →* (W →L[ℂ] W)) (e : X → W →L[ℂ] E)
    (he : Continuous fun z : W × X ↦ e z.2 z.1)
    (hi : ∀ w, (∀ x, e x w = 0) → w = 0)
    (p : Seminorm ℂ E) (hp : Continuous p) (h₀ : ∀ v, p v = 0 → v = 0)
    (hb : ∀ K : Set H, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ K, ∀ w t, 0 ≤ t → (∀ x, p (e x w) ≤ t) → ∀ x, p (e x (σ g w)) ≤ C * t) :
    ∃ q : BMSZ.Howe.Scale.Controlled σ, ∀ w, q.p w = 0 → w = 0 := by
  let a (x) := p.comp (e x).toLinearMap
  let q := ⨆ x, a x
  obtain ⟨r,hr,h⟩ := compact_family e he hp
  have ha : ∀ x, a x ≤ r := fun x w ↦ h x w
  have hr' : BddAbove (Set.range a) := ⟨r,Set.forall_mem_range.mpr ha⟩
  have hq : Continuous q := Seminorm.continuous_of_le hr (ciSup_le ha)
  have hl (w x) : p (e x w) ≤ q w := (le_ciSup hr' x) w
  have ht (K : Set H) (hk : IsCompact K) : ∃ C : ℝ,
      ∀ g ∈ K, ∀ w, q (σ g w) ≤ C * q w := by
    obtain ⟨C,hC,h'⟩ := hb _ hk
    refine ⟨C,fun g hg w ↦ ?_⟩
    rw [show q (σ g w) = ⨆ x, a x (σ g w) from Seminorm.iSup_apply hr']
    exact Real.iSup_le (h' g hg w _ (apply_nonneg _ _) (hl w))
      (mul_nonneg hC (apply_nonneg _ _))
  obtain ⟨C,hC,hC'⟩ := cost σ q ht
  refine ⟨⟨q,hq,C,hC,C.continuous,hC'⟩,fun w hw ↦ hi w fun x ↦ h₀ _ ?_⟩
  exact le_antisymm ((hl w x).trans_eq hw) (apply_nonneg _ _)

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
