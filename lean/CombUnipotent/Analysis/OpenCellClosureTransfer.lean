import CombUnipotent.Analysis.OpenCellClosureHilbert

/-! # Dual transfer of compact differential words -/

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
variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ U] [PolynormableSpace ℂ D]
  [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
  [FirstCountableTopology U] [CompleteSpace U] [T2Space U]
  [FirstCountableTopology D] [CompleteSpace D] [T2Space D]

variable {P : Set (ℝ → K)}

omit [PolynormableSpace ℂ D] [FirstCountableTopology D] [CompleteSpace D]
  [T2Space D] [IsUniformAddGroup D] in
theorem Word.dual {T : D →L[ℂ] D} (ht : Word (π ∘ i) P T)
    (m : MetricPair i σ B j v) (b : QuotientDual.Paired π σ B)
    (c : QuotientDual.Paired π ρ C) (hφ : ∀ d a, C d (φ a) = B d a)
    (hA : WeakOn (σ ∘ i) P) (hU : WeakOn (ρ ∘ i) P)
    (hI : WeakOn (fun k ↦ ρ (i k)⁻¹) P) :
    ∃ R S : U →L[ℂ] U, (∀ d u, C (T d) u = C d (R u)) ∧
      ∀ d a, v d = j a → ∃ a', v (T d) = j a' ∧ φ a' = S (φ a) := by
  induction ht with
  | identity => exact ⟨.id ℂ U, .id ℂ U, fun _ _ ↦ rfl, fun _ a e ↦ ⟨a,e,rfl⟩⟩
  | @derivative p T hp hd =>
    obtain ⟨R,hR⟩ := (hI p hp).derivative
    obtain ⟨F,hF⟩ := (hA p hp).derivative
    obtain ⟨S,hS⟩ := (Word.derivative (S := σ ∘ i) hp hF).transfer hU
      (φ := φ) (fun k ↦ b.equivariant c φ.toLinearMap hφ (i k))
    refine ⟨R,S,fun d u ↦ ?_,fun d a e ↦ ⟨F a,?_,hS a⟩⟩
    · let L : D →L[ℂ] ℂ := ⟨C.flip u,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
      let M : U →L[ℂ] ℂ := ⟨C d,c.continuous.comp (continuous_const.prodMk continuous_id)⟩
      have h₁ := (L.continuous.tendsto _).comp (hd d)
      have h₂ := (M.continuous.tendsto _).comp (hR u)
      simp only [Function.comp_def,delta,map_smul,map_sub] at h₁ h₂
      change Tendsto (fun n ↦ _ • (C (π (i (p (step n))) d) u - C (π (i (p 0)) d) u))
        _ (𝓝 (C (T d) u)) at h₁
      change Tendsto (fun n ↦ _ • (C d (ρ (i (p (step n)))⁻¹ u) - C d (ρ (i (p 0))⁻¹ u)))
        _ (𝓝 (C d (R u))) at h₂
      simp only [c.adjoint,inv_inv] at h₂
      exact tendsto_nhds_unique h₁ h₂
    · have h₁ := (v.continuous.tendsto _).comp (hd d)
      have h₂ := (j.continuous.tendsto _).comp (hF a)
      simp only [Function.comp_def,delta,map_smul,map_smulₛₗ,map_sub,starRingEnd_apply,
        map_inv₀,m.translate b e] at h₁ h₂
      exact tendsto_nhds_unique h₁ h₂
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨R,S,hR,hS⟩ := ih₁
    obtain ⟨L,M,hL,hM⟩ := ih₂
    refine ⟨L.comp R,S.comp M,fun d u ↦ ?_,fun d a e ↦ ?_⟩
    · rw [ContinuousLinearMap.comp_apply,hR,hL]; rfl
    · obtain ⟨a',e',h⟩ := hM d a e
      obtain ⟨a'',e'',h'⟩ := hS _ _ e'
      exact ⟨a'',e'',by rw [h',h]; rfl⟩

end Closure
end BMSZ.Analysis.OpenCell
