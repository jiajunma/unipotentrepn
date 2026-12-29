import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import CombUnipotent.Analysis.IntegralLeviFraction

/-! # Rational scalar systems with vanishing initial values -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Cycle Filter
open scoped Classical Topology

variable {Ω : Set ℂ}

theorem analytic {f : ℂ → ℂ} (hf : FracOn Ω f) (hΩ : Ω ∈ 𝓝 0) :
    AnalyticAt ℂ f 0 := by
  apply DifferentiableOn.analyticAt (s := interior Ω) _ (interior_mem_nhds.mpr hΩ)
  exact fun _ hz ↦ (hf.differentiable (mem_interior_iff_mem_nhds.mp hz)).differentiableWithinAt

theorem order_sum {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ) {d : ℕ∞}
    (h : ∀ i ∈ S, d ≤ analyticOrderAt (f i) 0) :
    d ≤ analyticOrderAt (∑ i ∈ S, f i) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,analyticOrderAt_eq_top.mpr (by simp)]
    exact le_top
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).trans le_analyticOrderAt_add

/-- The index set of the system may be infinite. Each equation has a
finite right hand side. Only the scalar coefficients near zero need
to be analytic. -/
theorem zero_system {ι σ : Type} [Fintype σ] (F : ι → ℂ → ℂ) (a : σ → ℂ → ℂ)
    (step : ι → σ → ι) (hΩ : Ω ∈ 𝓝 0) (h₁ : (1:ℂ) ∈ Ω)
    (hf : ∀ i, FracOn Ω (F i)) (ha : ∀ j, AnalyticAt ℂ (a j) 0)
    (h₀ : ∀ i, F i 0 = 0)
    (he : ∀ i, deriv (F i) =ᶠ[𝓝 0] ∑ j, a j * F (step i j)) :
    ∀ i, F i 1 = 0 := by
  have ho (n : ℕ) (i : ι) : (n : ℕ∞) ≤ analyticOrderAt (F i) 0 := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      have hd : analyticOrderAt (deriv (F i)) 0 + 1 = analyticOrderAt (F i) 0 := by
        simpa [h₀ i] using (analytic (hf i) hΩ).analyticOrderAt_deriv_add_one
      rw [Nat.cast_succ,← hd]
      apply add_le_add_left
      rw [analyticOrderAt_congr (he i)]
      refine order_sum _ _ (fun j _ ↦ ?_)
      rw [analyticOrderAt_mul (ha j) (analytic (hf _) hΩ)]
      exact (ih _).trans (le_add_self)
  intro i
  have h : analyticOrderAt (F i) 0 = ⊤ :=
    top_unique (ENat.forall_natCast_le_iff_le.mp (fun n _ ↦ ho n i))
  have hh : F i =ᶠ[𝓝 0] fun _ ↦ 0 := analyticOrderAt_eq_top.mp h
  suffices F i 1 = F i 0 from this.trans (h₀ i)
  apply (hf i).constant hΩ h₁
  filter_upwards [eventually_eventually_nhds.mpr hh] with z hz
  exact (hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq hz

end BMSZ.AC.Isometry
