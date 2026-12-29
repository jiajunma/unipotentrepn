import CombUnipotent.Analysis.NativeRallisTestBump

/-! # Detection by a smooth test supported near a chosen lift -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}
open Filter Topology Polar.Lie
open scoped Matrix.Norms.Operator

namespace Hecke

theorem native_test (d : R.CoverData) {U : Set R.G} (hu : U ∈ 𝓝 (1 : R.G)) :
    ∃ f : R.G → ℝ, (fun x ↦ (f x : ℂ)) ∈ testFunctions R.G ∧
      f 1 = 1 ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ U := by
  let B := (mat R.matrix).comp R.native.cover.proj
  have hb : Continuous B := (mat_cont R.matrix R.native.native).comp R.native.cover.cont
  have hk : {g | B g = 1}.Finite := by
    apply d.finite.subset
    intro g hg
    apply mat_injective R.matrix
    exact (show mat R.matrix (R.native.cover.proj g) = 1 from hg).trans (map_one _).symm
  have := R.native.localG
  exact small_test hb hk hu

theorem detect_one (d : R.CoverData) {c : R.G → ℂ} (hc : Continuous c) (hn : c 1 ≠ 0) :
    ∃ f : testFunctions R.G, (∫ g, f.val g * c g ∂R.dg) ≠ 0 := by
  let w := fun x ↦ c x * conj (c 1)
  have hw : Continuous w := hc.mul continuous_const
  have hw' : 0 < (w 1).re := by
    simp only [w,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨f,hf,h1,hp,hs⟩ := native_test d (U := {x | 0 < (w x).re})
    ((isOpen_lt (continuous_const (y := (0:ℝ))) hw.re).mem_nhds hw')
  have hg : Continuous (fun x ↦ (f x : ℂ) * w x) := hf.2.continuous.mul hw
  have hi := hg.integrable_of_hasCompactSupport (μ := R.dg) (hf.1.mul_right)
  have he (x) : 0 ≤ ((f x : ℂ) * w x).re := by
    rw [Complex.re_ofReal_mul]
    by_cases hz : f x = 0
    · rw [hz,zero_mul]
    exact mul_nonneg (hp x) (le_of_lt (hs hz))
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (x := 1) hg.re hi.re he
    (by rw [h1,Complex.ofReal_one,one_mul]; exact hw'.ne')
  refine ⟨⟨_,hf⟩,fun hz ↦ hpos.ne' ?_⟩
  rw [integral_re hi]
  change (∫ g, (f g : ℂ) * c g ∂R.dg) = 0 at hz
  simp only [w,← mul_assoc,integral_mul_const,hz,zero_mul,map_zero]

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
