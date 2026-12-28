import CombUnipotent.Theory.GoodIntegralTowerCutoff

/-! # Uniform approximation by a fixed finite combination of compact integrals -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

variable {G : Type} (n : ℕ) (T : Set (List ℝ → G → ℂ))

/-- At any accuracy use one linear combination for all sufficiently
large radii. Each entry of the list can increase separately. -/
def Samples : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∃ F ∈ Submodule.span ℂ T, ∃ R : ℝ, 0 ≤ R ∧
    ∀ rs : List ℝ, rs.length = n → (∀ r ∈ rs, R ≤ r) →
      ∀ g, ‖f g - F rs g‖ < ε}
  zero_mem' := by
    intro ε he
    refine ⟨0,Submodule.zero_mem _,0,le_rfl,fun rs _ _ g ↦ ?_⟩
    simpa using he
  add_mem' := by
    intro x y hx hy ε he
    obtain ⟨F,hF,R,hR,hx⟩ := hx _ (half_pos he)
    obtain ⟨K,hK,S,hS,hy⟩ := hy _ (half_pos he)
    refine ⟨F + K,Submodule.add_mem _ hF hK,max R S,hR.trans (le_max_left _ _),
      fun rs hn hr g ↦ ?_⟩
    have u := hx rs hn (fun r h ↦ (le_max_left _ _).trans (hr r h)) g
    have v := hy rs hn (fun r h ↦ (le_max_right _ _).trans (hr r h)) g
    simp only [Pi.add_apply,add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add u v).trans_eq (add_halves ε))
  smul_mem' := by
    intro c x hx ε he
    have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨F,hF,R,hR,hx⟩ := hx _ (div_pos he hc)
    refine ⟨c • F,Submodule.smul_mem _ c hF,R,hR,fun rs hn hr g ↦ ?_⟩
    simp only [Pi.smul_apply,← smul_sub,norm_smul]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans_lt ((lt_div_iff₀ hc).mp (hx rs hn hr g))

theorem sample {f : G → ℂ} (a : f ∈ Samples n T) (ε : ℝ) (he : 0 < ε) :
    ∃ F ∈ Submodule.span ℂ T, ∃ R : ℝ, 0 ≤ R ∧
      ∀ rs : List ℝ, rs.length = n → (∀ r ∈ rs, R ≤ r) →
        ∀ g, ‖f g - F rs g‖ < ε := a ε he

end BMSZ.Theory.GoodIntegral.TowerBounds
