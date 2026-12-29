import Mathlib.Analysis.Convex.PartitionOfUnity
import CombUnipotent.Analysis.NativeRallisJetAdjoint

/-! # A continuous cost from uniform translation bounds on compact sets -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
open Induction Induction.Packing

theorem cost {H W : Type} [Group H] [TopologicalSpace H] [NormalSpace H]
    [ParacompactSpace H] [WeaklyLocallyCompactSpace H]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (σ : H →* (W →L[ℂ] W)) (p : Seminorm ℂ W)
    (h : ∀ K : Set H, IsCompact K → ∃ C : ℝ,
      ∀ g ∈ K, ∀ w, p (σ g w) ≤ C * p w) :
    ∃ C : C(H,ℝ), (∀ g, 0 < C g) ∧ ∀ g w, p (σ g w) ≤ C g * p w := by
  let t (g : H) := {c : ℝ | 0 < c ∧ ∀ w, p (σ g w) ≤ c * p w}
  have hc (g) : Convex ℝ (t g) := by
    intro x hx y hy a b ha hb hab
    rw [smul_eq_mul,smul_eq_mul]
    have hl : 0 < a*x + b*y := by
      rcases ha.eq_or_lt with e|e
      · subst a
        rw [zero_mul,zero_add]
        rw [zero_add] at hab
        rw [hab,one_mul]
        exact hy.1
      exact add_pos_of_pos_of_nonneg (mul_pos e hx.1) (mul_nonneg hb hy.1.le)
    refine ⟨hl,fun w ↦ ?_⟩
    calc
      _ = a * p (σ g w) + b * p (σ g w) := by rw [← add_mul,hab,one_mul]
      _ ≤ a * (x * p w) + b * (y * p w) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 w) ha)
          (mul_le_mul_of_nonneg_left (hy.2 w) hb)
      _ = _ := by ring
  have hl (g : H) : ∃ c, ∀ᶠ y in 𝓝 g, c ∈ t y := by
    obtain ⟨K,hK,hg⟩ := exists_compact_mem_nhds g
    obtain ⟨C,hC⟩ := h K hK
    refine ⟨max 1 C,?_⟩
    filter_upwards [hg] with y hy
    exact ⟨one_pos.trans_le (le_max_left _ _),fun w ↦
      (hC _ hy w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg _ _))⟩
  obtain ⟨C,hC⟩ := exists_continuous_forall_mem_convex_of_local_const hc hl
  exact ⟨C,fun g ↦ (hC g).1,fun g ↦ (hC g).2⟩

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
