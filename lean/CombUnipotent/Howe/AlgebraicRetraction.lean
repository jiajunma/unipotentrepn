import CombUnipotent.Howe.AlgebraicWeight
import CombUnipotent.Howe.Lowest

/-!
# Compact retractions by scalar integration

Only the prescribed image of the retraction needs finite dimension.
Averaging on that domain avoids any need for a completion of the
ambient module. In particular the projection has its stated range.
-/

noncomputable section
namespace BMSZ.AC.Orbits

open Module MeasureTheory Analysis.SectionTen.Moment.Fock Howe

variable {K X : Type} [Group K] [AddCommGroup X] [Module ℂ X] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [T2Space K] {π : K →* End ℂ X}
  (hr : LocallyFinite π)

include hr in
theorem conjugates (P : End ℂ X) {C : Submodule ℂ X} [FiniteDimensional ℂ C]
    (hC : ∀ k x, x ∈ C → π k x ∈ C) (hp : ∀ x, P x ∈ C) (x : X) :
    FiniteMap (fun k ↦ π k (P (π k⁻¹ x))) := by
  apply FiniteMap.of_finite C (fun k ↦ hC k _ (hp _))
  intro L
  obtain ⟨ι,_,v,c,hc,he⟩ := hr.inverse x
  simp only [he,map_sum,map_smul,smul_eq_mul]
  exact continuous_finsetSum _ fun i _ ↦ (hc i).mul ((hr (P (v i))).scalar L)

include hr in
theorem projection (C : Submodule ℂ X) [FiniteDimensional ℂ C]
    (hC : ∀ k x, x ∈ C → π k x ∈ C) :
    ∃ T : End ℂ X, (∀ k x, T (π k x) = π k (T x)) ∧
      (∀ x, T x ∈ C) ∧ ∀ x ∈ C, T x = x := by
  letI := borel K
  have : BorelSpace K := ⟨rfl⟩
  let dk : Measure K := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  obtain ⟨D,hD⟩ := C.exists_isCompl
  let P := C.projection D hD
  let τ := fun k ↦ (π k).comp (P.comp (π k⁻¹))
  have ht : ∀ x, FiniteMap (fun k ↦ τ k x) :=
    conjugates hr P hC (Submodule.projection_apply_mem hD)
  refine ⟨mean dk ht,?_,?_,?_⟩
  · intro a x
    apply dual_ext
    intro l
    change l _ = (l.comp (π a)) (mean dk ht x)
    rw [mean_formula,mean_formula,← integral_mul_left_eq_self (fun k ↦ l (τ k (π a x))) a]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun k ↦ ?_
    change l (π (a*k) (P ((π (a*k)⁻¹ * π a) x))) = l ((π a * π k) (P (π k⁻¹ x)))
    rw [← map_mul,mul_inv_rev,inv_mul_cancel_right,← map_mul]
  · intro x
    exact mean_mem dk ht x C fun k ↦ hC k _ (Submodule.projection_apply_mem hD _)
  intro x hx
  apply mean_fixed
  intro k
  change π k (C.projection D hD (π k⁻¹ x)) = x
  rw [Submodule.projection_apply_of_mem_left hD (hC _ _ hx)]
  change (π k * π k⁻¹) x = x
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

end BMSZ.AC.Orbits
