import CombUnipotent.Theory.GoodIntegralTowerPropagate

/-! # Integrating the absolute oscillator coefficient against a common envelope -/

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

variable {A S : Stage} {e : ℝ} {n : ℕ} {X : Smooth A} (T : Theta S X n)
    (y v : Model T.l)

def osc (h : S.G) (g : A.G) := T.Ω.coeff (h,g) v (bar y)

theorem osc_cont (h : S.G) : Continuous (osc T y v h) :=
  (T.Ω.coeff_continuous _ _).comp (continuous_const.prodMk continuous_id)

theorem osc_estimate :
    ∃ c : ℝ, 0 < c ∧ ∀ h g, ‖osc T y v h g‖ ≤ c * kernel S A h g := by
  let B := Oscillator.jointChart T.descent.dual (T.pair.frames T.descent.dual)
  obtain ⟨p,q,_,_,a⟩ := oscillator_coeffBound B.op B.cont B.u B.v
  have b := a T.Ω.coeff _ _ B.model
  refine ⟨p v * q (bar y) + 1,add_pos_of_nonneg_of_pos
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) one_pos,fun h g ↦ ?_⟩
  exact (b (h,g) v (bar y)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

theorem integrated (he : 0 ≤ e) (hd : e < S.sig.kind.delta)
    (U : Radial A (A.order - e)) :
    ∃ V : Radial S (S.order - e), ∀ h,
      Integrable (fun g ↦ ‖osc T y v h g‖ * U.onGroup g) A.dg ∧
      (∫ g, ‖osc T y v h g‖ * U.onGroup g ∂A.dg) ≤ V.onGroup h := by
  obtain ⟨V,hv⟩ := propagate T.descent he hd U
  obtain ⟨c,hc,hb⟩ := osc_estimate T y v
  refine ⟨V.scale c hc,fun h ↦ ?_⟩
  let f := fun g ↦ ‖osc T y v h g‖ * U.onGroup g
  have hf : Continuous f := (osc_cont _ _ _ h).norm.mul U.continuous
  have hi (g) : ‖(f g : ℂ)‖ = f g := by
    rw [Complex.norm_real,Real.norm_of_nonneg]
    exact mul_nonneg (norm_nonneg _) (U.pos _).le
  have a := hv c hc.le h (fun g ↦ (f g : ℂ))
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
    (fun g ↦ (hi g).le.trans (mul_le_mul_of_nonneg_right (hb h g) (U.pos _).le))
  exact ⟨by simpa only [hi] using a.1.norm,by
    change (∫ g, f g ∂A.dg) ≤ c * V.onGroup h
    simpa only [hi] using a.2⟩

end BMSZ.Theory.GoodIntegral.TowerBounds
