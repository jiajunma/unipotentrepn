import CombUnipotent.AC.ReesFamilyTypes
import CombUnipotent.AC.ReesFiniteSpecialization
import CombUnipotent.Analysis.ThetaCompactTypes

/-! # Finite multiplicities descend from the compact family to a scalar specialization
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

variable {G : Type} [Group G] {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {v : G →* End ℂ X} {u : G →* End ℂ Y}

theorem types_descent {B : Type} [Ring B] [Module B X]
    (h : typesOver B v) (q : X →ₗ[ℂ] Y)
    (hc : ∀ r : B, ∃ c : ℂ, ∀ x, q (r • x) = c • q x)
    (j : Y →ₗ[ℂ] X) (hj : ∀ y, q (j y) = y) (he : ∀ g y, j (u g y) = v g (j y)) :
    FiniteTypes u := by
  intro W _ _ _ τ
  obtain ⟨S,hS,ht⟩ := h τ
  obtain ⟨U,hU,hm⟩ := finite_specializations q hc S hS
  refine ⟨U,hU,?_⟩
  intro f hf w
  have hh (g) (y) : (j.comp f) (τ g y) = v g (j.comp f y) := by
    rw [LinearMap.comp_apply,hf,he,LinearMap.comp_apply]
  rw [← hj (f w)]
  exact hm _ (ht _ hh w)

end BMSZ.AC.Rees
