import CombUnipotent.Analysis.OpenCellGeometryKernels

/-! # Admissibility on the contragredient alone implies density -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual

variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] {i : K → H}
  [FirstCountableTopology A] [FirstCountableTopology U] [CompleteSpace A] [CompleteSpace U]
  [PolynormableSpace ℂ A] [PolynormableSpace ℂ U]

omit [dk.IsOpenPosMeasure] in
theorem finite_average (b : QuotientDual.Paired π σ B) (c : QuotientDual.Paired π ρ C)
    (hφ : ∀ x a, C x (φ a) = B x a)
    (ha : Admissible dk i π)
    (hA : ∀ x, Continuous fun k ↦ σ (i k) x)
    (hU : ∀ u, Continuous fun k ↦ ρ (i k) u)
    {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) (u : U) :
    ∃ a, ∀ L : U →L[ℂ] ℂ, L (φ a) = ∫ k, κ k * L (ρ (i k) u) ∂dk := by
  obtain ⟨S,hS,hs⟩ := ha κ hk hf
  obtain ⟨v,hv⟩ := b.interpolate S (C.flip u)
  obtain ⟨a,h₁⟩ := accepts_compact (dk := dk) (i := i) hA κ hk v
  obtain ⟨w,h₂⟩ := accepts_compact (dk := dk) (i := i) hU κ hk u
  suffices he : φ a = w by rw [← he] at h₂; exact ⟨a,h₂⟩
  apply c.ext
  intro x
  rw [hφ]
  obtain ⟨y,hy,he⟩ := hs x
  let L : A →L[ℂ] ℂ := ⟨B x,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let M : U →L[ℂ] ℂ := ⟨C x,c.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let P : D →L[ℂ] ℂ := ⟨B.flip v,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let Q : D →L[ℂ] ℂ := ⟨C.flip u,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
  change L a = M w
  rw [h₁,h₂]
  change (∫ k, κ k * B x (σ (i k) v) ∂dk) = ∫ k, κ k * C x (ρ (i k) u) ∂dk
  simp_rw [b.adjoint,c.adjoint]
  exact (he P).symm.trans ((hv y hy).trans (he Q))

variable [Module ℝ U] [IsScalarTower ℝ ℂ U] [LocallyConvexSpace ℝ U]

theorem dense_of_admissible (b : QuotientDual.Paired π σ B) (c : QuotientDual.Paired π ρ C)
    (hφ : ∀ x a, C x (φ a) = B x a)
    (ha : Admissible dk i π) (hs : (Kernels.algebra (K := K)).SeparatesPoints)
    (hA : ∀ x, Continuous fun k ↦ σ (i k) x)
    (hU : ∀ u, Continuous fun k ↦ ρ (i k) u)
    (h₁ : ∀ u, ρ (i 1) u = u) : DenseRange φ := by
  intro u
  by_contra hn
  let S := φ.toLinearMap.range.topologicalClosure
  obtain ⟨L,r,hl,hw⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.restrictScalars ℝ).convex φ.toLinearMap.range.isClosed_topologicalClosure
    (show u ∉ S from hn)
  have hz (a : A) : L (φ a) = 0 := by
    by_contra h
    have hm : φ a ∈ S := φ.toLinearMap.range.le_topologicalClosure ⟨a,rfl⟩
    have he := hl _ (S.smul_mem ((r : ℂ) / L (φ a)) hm)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at he
    simp at he
  have hz' := Kernels.detect (dk := dk) hs (L.continuous.comp (hU u)) (fun κ hk hf ↦ by
    obtain ⟨a,he⟩ := finite_average b c hφ ha hA hU hk hf u
    exact (he L).symm.trans (hz a)) 1
  rw [Function.comp_apply,h₁] at hz'
  have he₀ := hl _ S.zero_mem
  rw [hz'] at hw
  rw [map_zero] at he₀
  exact lt_asymm he₀ hw

end BMSZ.Analysis.OpenCell
