import CombUnipotent.Analysis.OpenCellClosureRiesz

/-! # Density of smooth vectors admitting Hilbert representatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
variable [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
variable [PolynormableSpace ℂ A] [FirstCountableTopology A] [CompleteSpace A]

def matched (j : A →L[ℂ] Q) (v : D →L⋆[ℂ] Q) : Submodule ℂ A where
  carrier := {a | ∃ d, v d = j a}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a x ⟨d,h⟩ ⟨e,h'⟩
    exact ⟨d+e,by rw [map_add,map_add,h,h']⟩
  smul_mem' := by
    rintro c a ⟨d,h⟩
    exact ⟨star c • d,by simp [map_smulₛₗ,h]⟩

variable [Module ℝ A] [IsScalarTower ℝ ℂ A] [LocallyConvexSpace ℝ A]

omit [IsUniformAddGroup D] in
theorem MetricPair.dense_matched
    (m : MetricPair i σ B j v) (b : QuotientDual.Paired π σ B)
    (ha : Admissible dk i π)
    (hA : ∀ a, Continuous fun k ↦ σ (i k) a)
    (hI : ∀ a, Continuous fun k ↦ σ (i k)⁻¹ a)
    (hs : (Kernels.algebra (K := K)).SeparatesPoints)
    (h₁ : ∀ x, σ (i 1)⁻¹ x = x) :
    Dense (matched j v : Set A) := by
  intro a
  by_contra hn
  let S := (matched j v).topologicalClosure
  obtain ⟨L,r,hl,hw⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.restrictScalars ℝ).convex (matched j v).isClosed_topologicalClosure
    (show a ∉ S from hn)
  have hz (x : A) (hx : x ∈ matched j v) : L x = 0 := by
    by_contra h
    have hm : x ∈ S := (matched j v).le_topologicalClosure hx
    have he := hl _ (S.smul_mem ((r : ℂ) / L x) hm)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at he
    simp at he
  have hz' := Kernels.detect (dk := dk) hs (L.continuous.comp (hI a)).star (fun κ hk hf ↦ by
    obtain ⟨d,x,e,h⟩ := m.finite_match b ha hA hI hk hf a
    have he := congrArg (starRingEnd ℂ) ((h L).symm.trans (hz x ⟨d,e⟩))
    rw [← integral_conj,map_zero] at he
    simpa only [map_mul,starRingEnd_apply,star_star,Pi.star_apply,Function.comp_apply] using he) 1
  simp only [Pi.star_apply,Function.comp_apply,h₁,star_eq_zero] at hz'
  have he₀ := hl _ S.zero_mem
  rw [hz'] at hw
  rw [map_zero] at he₀
  exact lt_asymm he₀ hw

end Closure
end BMSZ.Analysis.OpenCell
