import CombUnipotent.Analysis.NativeRallisSourceLipschitz
import CombUnipotent.Analysis.NativeRallisSourceOrbit

/-! # Real-part derivative estimates on both sides of zero -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
theorem derivative_estimate {f : ℝ → ℂ} {v : ℂ} {C : ℝ}
    (hf : HasDerivAt f v 0) (hm : ∀ᶠ t in 𝓝 (0:ℝ), (f t).re ≤ (f 0).re + C * |t|) :
    |v.re| ≤ C := by
  have hd : HasDerivAt (fun t ↦ (f t).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  refine abs_le.mpr ⟨ge_of_tendsto hd.tendsto_slope_zero_left ?_,
    le_of_tendsto hd.tendsto_slope_zero_right ?_⟩
  · filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
    have hn : t < 0 := ht
    rw [abs_of_neg hn] at h
    rw [zero_add,smul_eq_mul,← div_eq_inv_mul]
    apply (le_div_iff_of_neg hn).mpr
    linarith
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  have hp : 0 < t := ht
  rw [abs_of_pos hp] at h
  rw [zero_add,smul_eq_mul,← div_eq_inv_mul]
  apply (div_le_iff₀ hp).mpr
  linarith

open Theory.GoodOscillator
variable {A : ClassicalGroup} {d : A.CoverData}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : A.G →* (E →L[ℂ] E)} {p : Seminorm ℂ E}

def LocalGrowth (d : A.CoverData) (π : A.G →* (E →L[ℂ] E)) (p : Seminorm ℂ E) : Prop :=
  ∀ X : tangentSpace A, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
    ∀ x, p (π (motion d X t) x) ≤ (1 + C * |t|) * p x

theorem local_of_exact (d : A.CoverData) (h : ExactCost π p) :
    LocalGrowth d π p := by
  obtain ⟨n,hn⟩ := h
  intro X
  obtain ⟨C,hC,hb⟩ := factor_lip d X n
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht x
  exact (hn _ _).trans (mul_le_mul_of_nonneg_right ht (apply_nonneg _ _))

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
