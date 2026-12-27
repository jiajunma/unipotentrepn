import CombUnipotent.Analysis.StarGenerationFatou

/-! # A dual coefficient estimate yields controlled approximations by one seed -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay
open MeasureTheory Filter Topology QuotientDual OpenCell.Frechet

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace G] {dg : Measure G} {w : G → ℝ}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {a : G → X} {f : G → ℂ} {x : X}

/-- A weak integral, including absolute integrability against every test. -/
def Represents (dg : Measure G) (a : G → X) (f : G → ℂ) (x : X) :=
  ∀ L : X →L[ℂ] ℂ, Integrable (fun g ↦ f g * L (a g)) dg ∧
    L x = ∫ g, f g * L (a g) ∂dg

theorem rapid_linear [OpensMeasurableSpace G] (hw : Continuous w) (hw' : ∀ g, 1 ≤ w g)
    {h : G → ℂ} (hf : f ∈ Rapid dg w) (hh : h ∈ Rapid dg w) (c d : ℂ) :
    (fun g ↦ c * f g + d * h g) ∈ Rapid dg w := by
  have hc := (continuous_const (y := c) |>.mul hf.1).add (continuous_const (y := d) |>.mul hh.1)
  refine ⟨hc,fun m ↦ ?_⟩
  apply (((hf.2 m).const_mul ‖c‖).add ((hh.2 m).const_mul ‖d‖)).mono'
    (hc.norm.mul (hw.pow m)).aestronglyMeasurable
  refine ae_of_all _ fun g ↦ ?_
  have hg := (pow_pos (one_pos.trans_le (hw' g)) m).le
  simp only [Pi.mul_apply,Pi.pow_apply,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hg)]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) hg).trans
  simp only [Pi.mul_apply,Pi.add_apply,norm_mul,add_mul,mul_assoc,le_refl]

omit [TopologicalSpace G] in
theorem Represents.linear {h : G → ℂ} {y : X} (hx : Represents dg a f x)
    (hy : Represents dg a h y) (c d : ℂ) :
    Represents dg a (fun g ↦ c * f g + d * h g) (c • x + d • y) := by
  intro L
  have h₁ := (hx L).1.const_mul c
  have h₂ := (hy L).1.const_mul d
  simp only [add_mul,mul_assoc]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    map_add,map_smul,map_smul,(hx L).2,(hy L).2,smul_eq_mul,smul_eq_mul]

namespace Weight
variable (W : Weight dg w)

/-- A lower estimate on the one scalar coefficient of each continuous functional.
The hypothesis only tests those functionals for which the weighted norm is finite. -/
def Lower (a : G → X) : Prop :=
  ∀ n : ℕ, ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ L : X →L[ℂ] ℂ,
    Integrable (fun g ↦ W.size n g * ‖L (a g)‖) dg →
      ∀ x, ‖L x‖ ≤ p x * ∫ g, W.size n g * ‖L (a g)‖ ∂dg

def ball (a : G → X) (n : ℕ) : Set X :=
  {x | ∃ f ∈ Rapid dg w, (∀ g, ‖f g‖ ≤ W.size n g) ∧ Represents dg a f x}

theorem zero_ball (a : G → X) (n : ℕ) : 0 ∈ W.ball a n := by
  refine ⟨fun _ ↦ 0,⟨continuous_const,fun _ ↦ by simp⟩,
    fun g ↦ by rw [norm_zero]; exact (W.size_pos n g).le,fun _ ↦ by simp⟩

variable [OpensMeasurableSpace G] [Module ℝ X] [IsScalarTower ℝ ℂ X]
theorem convex_ball (a : G → X) (n : ℕ) : Convex ℝ (W.ball a n) := by
  rintro x ⟨f,hf,hf',hx⟩ y ⟨g,hg,hg',hy⟩ b c hb hc he
  rw [← IsScalarTower.algebraMap_smul ℂ b,← IsScalarTower.algebraMap_smul ℂ c]
  refine ⟨_,rapid_linear W.continuous W.one_le hf hg b c,fun z ↦ ?_,hx.linear hy _ _⟩
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hb,
    Real.norm_of_nonneg hc]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf' z) hb)
    (mul_le_mul_of_nonneg_left (hg' z) hc)).trans
  rw [← add_mul,he,one_mul]

variable [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]

theorem controlled (ha : Continuous a) (h : W.Lower a)
    (hr : ∀ f ∈ Rapid dg w, ∃ x, Represents dg a f x) (n : ℕ) :
    ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ x, p x ≤ 1 → x ∈ closure (W.ball a n) := by
  obtain ⟨p,hp,hp'⟩ := h n
  refine ⟨p,hp,fun x hx ↦ ?_⟩
  by_contra hn
  obtain ⟨L,t,hl,ht⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (W.convex_ball a n).closure isClosed_closure hn
  have ht' : 0 ≤ t := le_of_lt (by simpa using hl 0 (subset_closure (W.zero_ball a n)))
  obtain ⟨hi,hb⟩ := W.polar n (L.continuous.comp ha) ht' (by
    intro f hf hf'
    obtain ⟨z,hz⟩ := hr f hf
    have h₀ := hl z (subset_closure (show z ∈ W.ball a n from ⟨f,hf,hf',hz⟩))
    exact ⟨(hz L).1,by simp only [Function.comp_apply,← (hz L).2]; exact h₀.le⟩)
  change t < (L x).re at ht
  exact ht.not_ge ((Complex.re_le_norm _).trans ((hp' L hi x).trans
    ((mul_le_mul_of_nonneg_left hb (apply_nonneg p x)).trans
      (mul_le_of_le_one_left ht' hx))))

end Weight

end BMSZ.Analysis.StarExact.Decay
