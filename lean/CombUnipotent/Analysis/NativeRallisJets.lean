import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeCriterion

/-!
# Local matrix tests on a finite cover

The local branches around different lifts of the identity can have
different values. Only the invariant derivatives within a branch enter.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Filter Topology MeasureTheory
open WavefrontRow.Incidence.Germs.Column Directional Directional.Schwartz
open scoped Classical ContDiff

namespace Hecke
variable {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  {B : G →* D}

def locally_smooth (B : G →* D) (f : G → ℂ) : Prop :=
  ∀ x : G, ∃ F : D → ℂ, ContDiff ℝ ∞ F ∧ ∀ᶠ y in 𝓝 x, f y = F (B y)

omit [CompleteSpace D] [IsTopologicalGroup G] in
theorem locally_smooth.cont {f : G → ℂ} (h : locally_smooth B f) (hb : Continuous B) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨F,hF,he⟩ := h x
  exact (hF.continuous.comp hb).continuousAt.congr_of_eventuallyEq he

theorem locally_smooth.jets {f : G → ℂ} (h : locally_smooth B f) (hb : Continuous B) :
    Jets f := by
  intro n
  induction n generalizing f with
  | zero => exact h.cont hb
  | succ n ih =>
    refine ⟨h.cont hb,?_⟩
    intro d (hd : Direction d)
    let g (x : G) := deriv (fun t ↦ f (x*d t)) 0
    have hs := line_regular hb hd
    have he (x : G) (F : D → ℂ) (hF : ContDiff ℝ ∞ F) (he : ∀ᶠ y in 𝓝 x, f y = F (B y)) :
        HasDerivAt (fun t ↦ f (x*d t)) (deriv (fun t ↦ F (B x * B (d t))) 0) 0 := by
      have hc : Tendsto (fun t ↦ x * d t) (𝓝 0) (𝓝 x) :=
        (continuous_const.mul hd.cont).tendsto' _ _ (by change x * d 0 = x; rw [hd.zero,mul_one])
      have ht : ContDiff ℝ ∞ (fun t ↦ F (B x * B (d t))) :=
        hF.comp (contDiff_const.mul hs)
      apply ((ht.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq
      filter_upwards [hc.eventually he] with t ht
      exact ht.trans (by rw [map_mul])
    refine ⟨g,ih ?_,?_⟩
    · intro x
      obtain ⟨F,hF,hu⟩ := h x
      refine ⟨fun z ↦ deriv (fun t ↦ F (z * B (d t))) 0,?_,?_⟩
      · have ha : ContDiff ℝ ∞ (fun z : D × ℝ ↦ F (z.1 * B (d z.2))) :=
          hF.comp (contDiff_fst.mul (hs.comp contDiff_snd))
        exact ha.fderiv_apply (f := fun z t ↦ F (z * B (d t)))
          (g := fun _ ↦ (0 : ℝ)) (k := fun _ ↦ (1 : ℝ)) (n := ∞)
          contDiff_const contDiff_const (by simp)
      filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
      exact (he y F hF hy).deriv
    intro x
    obtain ⟨F,hF,hu⟩ := h x
    exact (he x F hF hu).differentiableAt.hasDerivAt

end Hecke
end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary
