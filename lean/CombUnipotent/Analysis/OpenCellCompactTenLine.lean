import CombUnipotent.Analysis.OpenCellCompactTenSymplectic

/-! # A quaternionic elementary change of one line -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
namespace Siegel
namespace Quaternionic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (J : V →ₗ⋆[ℂ] V) (hJ : ∀ x, J (J x) = -x)

theorem norm_ne {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    a * conj a + b * conj b ≠ 0 := by
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add]
  apply Complex.ofReal_ne_zero.mpr
  rcases h with h|h
  · exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)).ne'

include hJ in
theorem solve {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) (w : V) :
    ∃ d, a • d - b • J d = w := by
  let c := a * conj a + b * conj b
  have he : conj c = c := by
    simp only [c,map_add,map_mul,starRingEnd_self_apply]
    ring
  refine ⟨c⁻¹ • (conj a • w + b • J w),?_⟩
  simp only [map_smulₛₗ,map_inv₀,he,map_add,starRingEnd_self_apply,hJ]
  rw [smul_comm a,smul_comm b,← smul_sub]
  have hx : a • (conj a • w + b • J w) - b • (a • J w + conj b • -w) = c • w := by
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      smul_neg,mul_comm b a]
    unfold c
    rw [add_smul]
    abel
  rw [hx,inv_smul_smul₀ (norm_ne h)]

theorem functional {p : Submodule ℂ V} {x y : V} (hx : x ∉ p) (hy : y ∉ p) :
    ∃ f : V →ₗ[ℂ] ℂ, f x ≠ 0 ∧ f y ≠ 0 ∧ p ≤ f.ker := by
  obtain ⟨f,hf,hpf⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨g,hg,hpg⟩ := Submodule.exists_le_ker_of_notMem hy
  by_cases h₁ : f y ≠ 0
  · exact ⟨f,hf,h₁,hpf⟩
  by_cases h₂ : g x ≠ 0
  · exact ⟨g,h₂,hg,hpg⟩
  push Not at h₁ h₂
  refine ⟨f+g,by simpa [h₂],by simpa [h₁],?_⟩
  intro v hv
  change f v + g v = 0
  rw [show f v = 0 from hpf hv,show g v = 0 from hpg hv,add_zero]

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
