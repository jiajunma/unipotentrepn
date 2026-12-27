import CombUnipotent.Analysis.HeisenbergContinuous
import CombUnipotent.Analysis.HeisenbergVacuum
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Strong derivatives of the Heisenberg action

For each Schwartz vector the position and momentum generators computed
by evaluation are also the infinitesimal operators of the L² representation.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory Filter
open scoped Topology

variable {l : ℕ}

theorem test_derivative (a : ℝ → Point l) (u u' v : Model l)
    (h : ∀ x t, HasDerivAt (fun s ↦ rho (a s) u x) (rho (a t) u' x) t) (t : ℝ) :
    HasDerivAt (fun s ↦ pairing (rho (a s) u) v) (pairing (rho (a t) u') v) t := by
  let F (y : Model l) (s : ℝ) (x : Coord l) := rho (a s) y x * star (v x)
  have hm (y : Model l) (s : ℝ) : AEStronglyMeasurable (F y s) volume :=
    ((rho (a s) y).continuous.mul v.continuous.star).aestronglyMeasurable
  have hb (y : Model l) (s : ℝ) (x : Coord l) : ‖F y s x‖ ≤ bound y * ‖v x‖ := by
    unfold F
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (rho_bound _ _ _) (norm_nonneg _)
  have hi (y : Model l) := (v.integrable (μ := volume)).norm.const_mul (bound y)
  have ht := (hi u).mono' (hm u t) (Eventually.of_forall (hb u t))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F u') (F := F u)
    (univ_mem : Set.univ ∈ 𝓝 t) (Eventually.of_forall (hm u)) ht (hm u' t)
    (Eventually.of_forall fun x s _ ↦ hb u' s x) (hi u')
    (Eventually.of_forall fun x s _ ↦ (h x s).mul_const (star (v x)))).2


private theorem separate {x y : Hilbert l}
    (h : ∀ v : Model l, inner ℂ (wave v) x = inner ℂ (wave v) y) : x = y := by
  have he (z : Hilbert l) : inner ℂ z x = inner ℂ z y := by
    refine wave_dense.induction ?_ (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) z
    rintro _ ⟨v,rfl⟩
    exact h v
  exact ext_inner_left ℂ he

theorem strong_derivative (a : ℝ → Point l) (u u' : Model l)
    (h : ∀ x t, HasDerivAt (fun s ↦ rho (a s) u x) (rho (a t) u' x) t)
    (hc : Continuous (fun t ↦ unitaryRho (a t) (wave u'))) (t : ℝ) :
    HasDerivAt (fun s ↦ unitaryRho (a s) (wave u)) (unitaryRho (a t) (wave u')) t := by
  let f (s : ℝ) := unitaryRho (a s) (wave u)
  let g (s : ℝ) := unitaryRho (a s) (wave u')
  have hi (v : Model l) (s : ℝ) :
      inner ℂ (wave v) (f s) = pairing (rho (a s) u) v := by
    rw [show f s = wave (rho (a s) u) from unitaryRho_wave ..]
    exact inner_eq _ _
  have hj (v : Model l) (s : ℝ) :
      inner ℂ (wave v) (g s) = pairing (rho (a s) u') v := by
    rw [show g s = wave (rho (a s) u') from unitaryRho_wave ..]
    exact inner_eq _ _
  have he : f = fun b ↦ (∫ s in (0:ℝ)..b, g s) + f 0 := by
    ext1 b
    apply separate
    intro v
    let L := innerSL ℂ (wave v)
    have hd (s : ℝ) : HasDerivAt (fun t ↦ L (f t)) (L (g s)) s := by
      change HasDerivAt (fun t ↦ inner ℂ (wave v) (f t)) (inner ℂ (wave v) (g s)) s
      simp_rw [hi,hj]
      exact test_derivative a u u' v h s
    change L (f b) = L ((∫ s in (0:ℝ)..b, g s) + f 0)
    have hg : Continuous g := hc
    rw [map_add,← L.intervalIntegral_comp_comm (hg.intervalIntegrable 0 b),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((L.continuous.comp hg).intervalIntegrable _ _),sub_add_cancel]
  change HasDerivAt f (g t) t
  rw [he]
  have hg : Continuous g := hc
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).add_const (f 0)

theorem position_strong (v : Coord l) (u : Model l) (t : ℝ) :
    HasDerivAt (fun s ↦ unitaryRho (qline v s) (wave u))
      (unitaryRho (qline v t) (wave (position v u))) t :=
  strong_derivative _ _ _ (position_deriv v u)
    (strong_rho (qline v) (by unfold qline; fun_prop) continuous_const continuous_const _) _

theorem momentum_strong (v : Coord l) (u : Model l) (t : ℝ) :
    HasDerivAt (fun s ↦ unitaryRho (pline v s) (wave u))
      (unitaryRho (pline v t) (wave (momentum v u))) t :=
  strong_derivative _ _ _ (momentum_deriv v u)
    (strong_rho (pline v) continuous_const (by unfold pline; fun_prop) continuous_const _) _

/-- Action of the complex vector e - i f on the dense invariant subspace. -/
theorem infinitesimal_strong (v : Coord l) (u : Model l) :
    deriv (fun t ↦ unitaryRho (qline v t) (wave u)) 0 -
      Complex.I • deriv (fun t ↦ unitaryRho (pline v t) (wave u)) 0 =
      wave (annihilator v u) := by
  rw [(position_strong _ _ _).deriv,(momentum_strong _ _ _).deriv,
    qline_zero,pline_zero,unitaryRho_wave,unitaryRho_wave,rho_one,rho_one,
    ← map_smul,← map_sub]
  rfl

end BMSZ.Analysis.Heisenberg
