import CombUnipotent.Analysis.StarGenerationWeight
import CombUnipotent.Analysis.NativeRallisSourceIntegrated

/-! # Weighted orbit squares of a continuous Hilbert seminorm -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive MeasureTheory StarExact
open scoped NNReal

variable {G E : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} {w : G → ℝ}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {p q : Seminorm ℂ E}

structure Average (dg : Measure G) (w : G → ℝ) (π : G →* (E →L[ℂ] E))
    (m : ℕ) (p q : Seminorm ℂ E) : Prop where
  summable : ∀ x, Integrable (fun g ↦ (w g ^ m)⁻¹ * (p (π g x))^2) dg
  square : ∀ x, (q x)^2 = ∫ g, (w g ^ m)⁻¹ * (p (π g x))^2 ∂dg

theorem average (W : Decay.Weight dg w) (hs : ∀ x, Continuous fun g ↦ π g x)
    (hp : Continuous p) (hJ : HasForm p)
    (hm : ∃ (k : ℕ) (r : Seminorm ℂ E),
      Continuous r ∧ ∀ g x, p (π g x) ≤ w g ^ k * r x) :
    ∃ (m : ℕ) (q : Seminorm ℂ E), Continuous q ∧ HasForm q ∧ Average dg w π m p q := by
  obtain ⟨k,r,hr,hb⟩ := hm
  let m := k*2 + W.power
  let f (g : G) (x : E) : ℝ := (w g ^ m)⁻¹ * (p (π g x))^2
  have hn (g x) : 0 ≤ f g x :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (W.pos g).le _)) (sq_nonneg _)
  have hle (x g) : f g x ≤ (w g ^ W.power)⁻¹ * (r x)^2 := by
    have hw := W.pos g
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (hb g x) 2)
      (by positivity : 0 ≤ (w g ^ m)⁻¹)).trans_eq ?_
    rw [show m = k*2 + W.power from rfl, pow_add, pow_mul]
    field_simp
  have hi (x) : Integrable (fun g ↦ f g x) dg := by
    have hc : Continuous fun g ↦ f g x :=
      ((W.continuous.pow m).inv₀ (fun g ↦ (pow_pos (W.pos g) _).ne')).mul ((hp.comp (hs x)).pow 2)
    exact (W.integral.mul_const ((r x)^2)).mono' hc.aestronglyMeasurable
      (.of_forall fun g ↦ (Real.norm_of_nonneg (hn g x)).trans_le (hle x g))
  obtain ⟨J,h⟩ := hJ
  let T (g : G) : Form E := (↑((w g ^ m)⁻¹) : ℂ) • pull J (π g).toLinearMap
  have he (g x) : T g x x = ↑(f g x) := by
    simp only [T,f,LinearMap.smul_apply,smul_eq_mul,pull_apply,h,Complex.ofReal_mul,
      Complex.ofReal_inv,Complex.ofReal_pow,ContinuousLinearMap.coe_coe]
  obtain ⟨q,hq,ha⟩ := integrated T f hn he hi
  refine ⟨m,q,?_,hq,hi,ha⟩
  let C := ∫ g, (w g ^ W.power)⁻¹ ∂dg
  let c : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩
  have hC : 0 ≤ C := integral_nonneg fun g ↦ inv_nonneg.mpr (pow_nonneg (W.pos _).le _)
  refine Seminorm.continuous_of_le (q := c • r) (continuous_const.mul hr) (fun x ↦ ?_)
  change q x ≤ Real.sqrt C * r x
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _))
  rw [ha,mul_pow,Real.sq_sqrt hC]
  exact (integral_mono (hi x) (W.integral.mul_const _) (hle x)).trans_eq (integral_mul_const _ _)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
