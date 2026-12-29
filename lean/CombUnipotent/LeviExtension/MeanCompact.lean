import CombUnipotent.Analysis.IntegralTenSchur

/-! # A normalized mean for scalar functions tested on a compact subgroup -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

open MeasureTheory
variable {L H : Type} [Group L] [TopologicalSpace L] [CompactSpace L]
  [IsTopologicalGroup L] [Group H]

/-- Extend Haar integration from functions admitting continuous
restriction. Only these functions are used for the invariance test. -/
theorem compact_mean (i : L →* H) :
    ∃ R : Dual ℂ (H → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      ∀ f : H → ℂ, Continuous (fun x ↦ f (i x)) →
        ∀ k : L, R (fun h ↦ f (i k * h)) = R f := by
  let := borel L
  have : BorelSpace L := ⟨rfl⟩
  let μ : Measure L := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let T : Submodule ℂ (H → ℂ) :=
    { carrier := {f | Continuous (fun x ↦ f (i x))}
      zero_mem' := continuous_const
      add_mem' := fun {_ _} a b ↦ Continuous.add a b
      smul_mem' := fun c _ a ↦ continuous_const.smul a }
  have hi (f : T) : Integrable (fun x ↦ f.val (i x)) μ :=
    Continuous.integrable_of_hasCompactSupport f.prop (HasCompactSupport.of_compactSpace _)
  let A : Dual ℂ T :=
    { toFun := fun f ↦ ∫ x, f.val (i x) ∂μ
      map_add' := fun f g ↦ integral_add (hi f) (hi g)
      map_smul' := fun c f ↦ integral_smul c (fun x ↦ f.val (i x)) }
  obtain ⟨R,hR⟩ := A.exists_extend
  have e (f : H → ℂ) (hf : Continuous fun x ↦ f (i x)) :
      R f = ∫ x, f (i x) ∂μ := DFunLike.congr_fun hR ⟨f,hf⟩
  refine ⟨R,fun c ↦ ?_,fun f hf k ↦ ?_⟩
  · rw [e _ continuous_const]
    simp
  · have ht : Continuous (fun x ↦ f (i k * i x)) := by
      simp_rw [← map_mul]
      exact hf.comp (continuous_const.mul continuous_id)
    rw [e _ ht,e _ hf]
    simp_rw [← map_mul]
    exact integral_mul_left_eq_self (fun x ↦ f (i x)) k

end BMSZ.Theory.LeviExtension.CompactBase
