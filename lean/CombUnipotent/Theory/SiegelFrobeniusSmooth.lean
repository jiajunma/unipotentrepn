import CombUnipotent.Theory.SiegelFrobeniusMotion

/-! # Smooth compact coefficients, including the determinant twist -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  (χ : UnitaryCharacter R.G)

def twisted : R.G →* (Model n →L[ℂ] Model n) := χ.twist (Symplectic.target d.ambient).act

theorem strong (v : Model n) : Continuous fun g ↦ twisted d χ g v :=
  χ.strong _ (fun w ↦ (d.ambient.strong w).comp (continuous_id.prodMk continuous_const)) v

theorem along {γ : ℝ → R.G} (h : Direction γ) (v : Model n) :
    ∃ w : Model n, ∀ L : Model n →L[ℂ] ℂ,
      HasDerivAt (fun t ↦ L (twisted d χ (γ t) v)) (L w) 0 := by
  obtain ⟨Z,hZ⟩ := derivative d h
  have ht := (OneParam.differentiable (χ.val ∘ γ) (χ.cont.comp h.cont)
    (by rw [Function.comp_apply,h.zero,map_one])
    (by intro x y; rw [Function.comp_apply,h.add,map_mul]; rfl) 0).hasDerivAt
  refine ⟨deriv (χ.val ∘ γ) 0 • v + Z v,fun L ↦ ?_⟩
  change HasDerivAt (fun t ↦ L (χ.val (γ t) • (Symplectic.target d.ambient).act (γ t) v)) _ _
  simp only [map_smul,smul_eq_mul,map_add]
  have hu := ht.mul (hZ v L)
  simpa only [Function.comp_apply,h.zero,map_one,one_mul,one_apply_eq_self] using! hu

attribute [local instance] dk_compact

theorem compact (v : Model n) (L : Model n →L[ℂ] ℂ) (j : ℕ) :
    Extension.order {δ : ℝ → R.native.K | Direction δ}
      (fun k ↦ L (twisted d χ k.val v)) j := by
  have hc (u) : Continuous (fun a : R.native.K ↦ L (twisted d χ a.val u)) :=
     L.continuous.comp ((strong d χ u).comp continuous_subtypeVal)
  induction j generalizing v with
  | zero => exact hc v
  | succ j ih =>
    rw [Extension.order]
    refine ⟨hc v,fun δ hδ ↦ ?_⟩
    change Direction δ at hδ
    have h : Direction (fun t ↦ (δ t).val) :=
      ⟨continuous_subtypeVal.comp hδ.cont,by rw [hδ.zero]; rfl,
        fun t u ↦ by rw [hδ.add]; rfl⟩
    obtain ⟨w,hw⟩ := along d χ h v
    refine ⟨_,ih w,fun a ↦ ?_⟩
    simp only [Subgroup.coe_mul,map_mul]
    exact hw (L.comp (twisted d χ a.val))

end BMSZ.Theory.SiegelFrobenius
