import CombUnipotent.Theory.GoodIntegralProduct

/-! # Smooth local coordinates for multiplying the parabolic by the compact group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open ContDiff

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {P : Subgroup G} {i : K →* G}

theorem Multiplication.split (m : Multiplication P i) (hi : Continuous i)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X → G} {z : X} (hx : Continuous x) (h₀ : x z = 1)
    (h : ContDiff ℝ ∞ (m.T ∘ x)) :
    ∃ a : X → m.V, ContDiffAt ℝ ∞ a z ∧
      ∀ᶠ y in 𝓝 z, x y = (m.p (a y)).val * i (m.k (a y)) := by
  have hp := word_regular (R := m.T.comp P.subtype)
    (m.cont.comp continuous_subtypeVal) m.parabolic
  have hk := word_regular (R := m.T.comp i) (m.cont.comp hi) m.compact
  have hm : ContDiff ℝ ∞ (m.T ∘ fun y ↦ (m.p y).val * i (m.k y)) := by
    simp only [Function.comp_def,map_mul]
    exact hp.mul hk
  obtain ⟨v,_,hv,he⟩ := m.frame.retract m.cont
    ((continuous_subtypeVal.comp m.parabolic.continuous).mul (hi.comp m.compact.continuous))
    (by rw [m.parabolic.zero,m.compact.zero,map_one]; exact one_mul _) hm
  refine ⟨v ∘ m.T ∘ x,?_,?_⟩
  · apply ContDiffAt.comp z _ h.contDiffAt
    rw [Function.comp_apply,h₀,map_one]
    exact hv
  · filter_upwards [(hx.tendsto' z 1 h₀).eventually he] with y hy
    exact hy.symm

end Directional

end BMSZ.Theory.GoodIntegral
