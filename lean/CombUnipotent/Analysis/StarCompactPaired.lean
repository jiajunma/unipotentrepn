import CombUnipotent.Analysis.StarCompactPresent

/-! # Compact averages of a finite direct sum -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {ι H : Type*} [Fintype ι] [Group H] {U V : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, TopologicalSpace (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, TopologicalSpace (V i)]
  {B : ∀ i, Pairing (U i) (V i)}
  {π : ∀ i, H → U i →L[ℂ] U i} {σ : ∀ i, H → V i →L[ℂ] V i}

namespace IntegralTests

theorem paired_sum (b : ∀ i, QuotientDual.Paired (π i) (σ i) (B i)) :
    QuotientDual.Paired (piAct π) (piAct σ) (sumPair B) := by
  classical
  constructor
  · simp only [sumPair_apply]
    exact continuous_finsetSum _ fun i _ ↦ (b i).continuous.comp
      (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))
  · intro x hx
    funext i
    apply (b i).left
    intro v
    specialize hx (Pi.single i v)
    rw [sumPair_apply,Finset.sum_eq_single i] at hx
    · simpa using hx
    · intro j _ h
      rw [Pi.single_eq_of_ne h,map_zero]
    · simp
  · intro v hv
    funext i
    apply (b i).right
    intro x
    specialize hv (Pi.single i x)
    rw [sumPair_apply,Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ h
      rw [Pi.single_eq_of_ne h,map_zero,LinearMap.zero_apply]
    · simp
  · intro g x v
    apply Finset.sum_congr rfl
    exact fun i _ ↦ (b i).adjoint g (x i) (v i)

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  {i : K → H}

omit [Group K] [Group H] [Fintype ι] [MeasurableSpace K] [CompactSpace K]
  [OpensMeasurableSpace K] in
theorem strong_sum (hc : ∀ j u, Continuous fun k ↦ π j (i k) u) (v : ∀ j, U j) :
    Continuous fun k ↦ piAct π (i k) v :=
  continuous_pi fun j ↦ hc j (v j)

omit [Group K] in
theorem weak_sum {κ : K → ℂ} (hκ : Continuous κ) (y : ∀ j, U j) (x : K → ∀ j, U j)
    (hc : Continuous x)
    (h : ∀ j, ∀ L : U j →L[ℂ] ℂ, L (y j) = ∫ k, κ k * L (x k j) ∂dk)
    (L : (∀ j, U j) →L[ℂ] ℂ) :
    L y = ∫ k, κ k * L (x k) ∂dk := by
  classical
  let f j := L.comp (ContinuousLinearMap.single ℂ U j)
  have hs (z : ∀ j, U j) : L z = ∑ j, f j (z j) := by
    simp only [f,ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
      ← map_sum,Finset.univ_sum_single]
  simp only [hs,Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ h j _
  · exact fun j _ ↦ (hκ.mul ((f j).continuous.comp
      ((continuous_apply j).comp hc))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

omit [Group K] [Group H] in
theorem accepts_sum (hc : ∀ j u, Continuous fun k ↦ π j (i k) u)
    (h : ∀ j, Accepts dk i (π j) {κ | Continuous κ}) :
    Accepts dk i (piAct π) {κ | Continuous κ} := by
  intro κ hκ x
  choose y hy using fun j ↦ h j κ hκ (x j)
  exact ⟨y,weak_sum hκ y _ (strong_sum hc x) hy⟩

theorem admissible_sum (hc : ∀ j u, Continuous fun k ↦ π j (i k)⁻¹ u)
    (h : ∀ j, Admissible dk i (π j)) : Admissible dk i (piAct π) := by
  intro κ hκ hf
  choose S hS hs using fun j ↦ h j κ hκ hf
  let W := LinearMap.pi (fun j ↦ (S j).subtype.comp (LinearMap.proj j (φ := fun j ↦ S j)))
  let := hS
  refine ⟨LinearMap.range W, inferInstance,fun x ↦ ?_⟩
  choose y hy h using fun j ↦ hs j (x j)
  exact ⟨y,⟨fun j ↦ ⟨y j,hy j⟩,rfl⟩,
    weak_sum hκ y _ (continuous_pi fun j ↦ hc j (x j)) h⟩

end IntegralTests
end BMSZ.Analysis.StarExact
