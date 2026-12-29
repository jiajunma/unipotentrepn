import CombUnipotent.Analysis.HeisenbergAverages
import CombUnipotent.Analysis.IntegralFockAdjoint

/-!
# A differentiable scalar for a one-parameter group of implementers

An interval average of the vacuum has a differentiable orbit against
every continuous linear functional. Its self coefficient is nonzero at
the identity. This fixes the scalar ambiguity in the covariance equation.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg

open MeasureTheory OpenCell.Frechet SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped InnerProductSpace ContDiff
attribute [local instance] Kernel.schwartz_poly

variable {l : ℕ} (T : ℝ → Implementer l) (h₀ : ∀ u, (T 0).op u = u)
  (ha : ∀ t s u, (T (t+s)).op u = (T t).op ((T s).op u))
  (hc : ∀ u, Continuous fun t ↦ (T t).op u)

include h₀ ha hc in
theorem average_window :
    ∃ v : Model l, pairing v v ≠ 0 ∧ Differentiable ℝ fun t ↦ pairing v ((T t).op v) := by
  let f (s : ℝ) := (T s).op (Vacuum.vector l)
  let F (L : Model l →L[ℂ] ℂ) (x : ℝ) := ∫ s in (0:ℝ)..x, L (f s)
  have hF (L : Model l →L[ℂ] ℂ) (x : ℝ) : HasDerivAt (F L) (L (f x)) x := by
    have h := L.continuous.comp (hc (Vacuum.vector l))
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  obtain ⟨r, hr⟩ : ∃ r, F (pairCLM (Vacuum.vector l)) r ≠ 0 := by
    by_contra! he
    have h := hF (pairCLM (Vacuum.vector l)) 0
    rw [funext he, pairCLM_apply, show f 0 = Vacuum.vector l from h₀ _, unit] at h
    exact one_ne_zero (h.unique (hasDerivAt_const _ _))
  have : (uniformity (Model l)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have hf : Continuous f := hc _
  have hs (a b : ℝ) : SummableIn (volume.restrict (Set.Ioc a b)) f :=
    SummableIn.of_bound hf.stronglyMeasurable fun p hp ↦
      ⟨fun s ↦ p (f s), (hp.comp hf).integrableOn_Ioc, fun _ ↦ le_rfl⟩
  let v := (hs 0 r).integral - (hs r 0).integral
  have hv (L : Model l →L[ℂ] ℂ) : L v = F L r := by
    unfold v
    rw [map_sub, ((hs 0 r).represents L).2, ((hs r 0).represents L).2]
    rfl
  refine ⟨v, ?_, ?_⟩
  · rw [pairing_wave, ne_eq, inner_self_eq_zero]
    intro hz
    have h : v = 0 := wave_injective (hz.trans (map_zero _).symm)
    exact hr ((hv _).symm.trans (by rw [h, map_zero]))
  have hd (L : Model l →L[ℂ] ℂ) : Differentiable ℝ fun t ↦ L ((T t).op v) := by
    have he (t : ℝ) : L ((T t).op v) = F L (t+r) - F L t := by
      have h : Continuous (fun s ↦ L (f s)) := L.continuous.comp hf
      have hv' := hv (L.comp (T t).op.toContinuousLinearMap)
      change L ((T t).op v) = ∫ s in (0:ℝ)..r, L ((T t).op ((T s).op (Vacuum.vector l))) at hv'
      rw [hv']
      simp_rw [← ha]
      change (∫ s in (0:ℝ)..r, L (f (t+s))) = _
      unfold F
      rw [intervalIntegral.integral_comp_add_left (f := fun s ↦ L (f s)), add_zero,
        ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 t)
          (h.intervalIntegrable t (t+r)), add_sub_cancel_left]
    rw [funext he]
    have h : Differentiable ℝ (F L) := fun x ↦ (hF L x).differentiableAt
    exact (h.comp (differentiable_id.add_const _)).sub h
  have h := Complex.conjCLE.differentiable.comp (hd (pairCLM v))
  simpa only [Function.comp_def, pairCLM_apply, pairing_wave, Complex.conjCLE_apply,
    inner_conj_symm] using h

include ha in
theorem smooth_of_orbit_derivatives
    (h : ∀ u, ∃ v, ∀ L : Model l →L[ℂ] ℂ,
      HasDerivAt (fun s ↦ L ((T s).op u)) (L v) 0) (u : Model l) (L : Model l →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun t ↦ L ((T t).op u)) := by
  choose D hD using h
  have hd (v t) : HasDerivAt (fun x ↦ L ((T x).op v)) (L ((T t).op (D v))) t := by
    have he : HasDerivAt (fun z ↦ L ((T (t+z)).op v)) (L ((T t).op (D v))) (t-t) := by
      simp only [sub_self, ha]
      exact hD v (L.comp (T t).op.toContinuousLinearMap)
    simpa only [add_sub_cancel] using he.comp_sub_const t t
  apply contDiff_infty.mpr
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ (hd u t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd u t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun x ↦ L ((T x).op u)) =
      fun t ↦ L ((T t).op (D u)) from funext fun t ↦ (hd u t).deriv]
    exact ih _

end BMSZ.Analysis.Heisenberg
