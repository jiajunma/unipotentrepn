import CombUnipotent.Analysis.OpenCellCompactExtensionTheorem

/-! # A telescoping rule for products of one-parameter subgroups -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem line_variation {d : ℝ → H} (hd : Direction d) {f g : H → ℂ}
    (hg : Continuous g)
    (h : ∀ x t, HasDerivAt (fun u ↦ f (x*d u)) (g (x*d t)) t) :
    ∃ A : H × ℝ → ℂ, Continuous A ∧ (∀ x, A (x,0) = g x) ∧
      ∀ x t, f (x*d t) = f x + t • A (x,t) := by
  let A (z : H × ℝ) := ∫ u in (0:ℝ)..1, g (z.1*d (z.2*u))
  refine ⟨A,?_,?_,?_⟩
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : H × ℝ ↦ fun u ↦ g (z.1*d (z.2*u))) _ continuous_const
    exact hg.comp (continuous_fst.fst.mul (hd.cont.comp (continuous_fst.snd.mul continuous_snd)))
  · intro x
    simp [A,hd.zero]
  · intro x t
    have he (u : ℝ) : HasDerivAt (fun v ↦ f (x*d (t*v))) (t • g (x*d (t*u))) u := by
      simpa only [mul_one,Function.comp_def] using
        (h x (t*u)).scomp u ((hasDerivAt_id' u).const_mul t)
    have hc : Continuous (fun u ↦ t • g (x*d (t*u))) :=
      by have := hd.cont; fun_prop
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun u _ ↦ he u) (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul,mul_one,mul_zero,hd.zero,mul_one] at hh
    exact (sub_eq_iff_eq_add'.mp hh.symm)

theorem line_step {d : ℝ → H} (hd : Direction d) {f g : H → ℂ}
    (hg : Continuous g)
    (h : ∀ x t, HasDerivAt (fun u ↦ f (x*d u)) (g (x*d t)) t)
    {x : ℝ → H} {t : ℝ → ℝ} {a : ℂ} {b : ℝ}
    (hx : ContinuousAt x 0) (ha : HasDerivAt (f ∘ x) a 0)
    (ht : t 0 = 0) (hb : HasDerivAt t b 0) :
    HasDerivAt (fun u ↦ f (x u*d (t u))) (a + b • g (x 0)) 0 := by
  obtain ⟨A,hA,hz,he⟩ := line_variation hd hg h
  simp_rw [he]
  refine ha.add ?_
  have hc := hA.continuousAt.comp (hx.prodMk hb.continuousAt)
  have ht' := hb.tendsto_slope_zero.smul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def,ht,hz,sub_zero,zero_smul,smul_assoc,zero_add] using ht'

end Extension
end Compact
end BMSZ.Analysis.OpenCell
