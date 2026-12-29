import CombUnipotent.LeviExtension.BaseTranslation

/-! # Finite rank convolution by a compact coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open MeasureTheory Module Analysis Analysis.OpenCell Analysis.OpenCell.Frechet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

/-- Left invariance expresses convolution in the right translates of
the kernel, for every input in the full space of continuous functions. -/
theorem in_right_orbit (b : C(K,ℂ)) (hb : QuotientDual.FiniteKernel b)
    (f g : C(K,ℂ)) (he : Represents μ (fun k ↦ b k • left K k f) g) :
    g ∈ Howe.orbit (right K) b := by
  have := right_finite b hb
  obtain ⟨A,hA⟩ := Howe.compact_average μ (T := right K)
    (f.continuous.comp continuous_inv) right_continuous
  have hg : g = A b := by
    apply ContinuousMap.ext
    intro x
    let L := ContinuousMap.evalCLM ℂ x (M := ℂ)
    change L g = L (A b)
    rw [(he L).2,(hA b L).2]
    simp only [map_smul,smul_eq_mul]
    rw [← integral_mul_left_eq_self _ x]
    apply integral_congr_ae
    filter_upwards with k
    change b (x*k) * f ((x*k)⁻¹*x) = f k⁻¹ * b (x*k)
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,mul_comm]
  rw [hg]
  exact Howe.represents_mem (hA b) (Howe.orbit (right K) b).isClosed_of_finiteDimensional
    (fun k ↦ Submodule.smul_mem _ _ (Howe.orbit_mem _ _ k))

theorem finite_average (b : C(K,ℂ)) (hb : QuotientDual.FiniteKernel b) :
    ∃ A : C(K,ℂ) →L[ℂ] C(K,ℂ), FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      ∀ f, Represents μ (fun k ↦ b k • left K k f) (A f) := by
  obtain ⟨A,hA⟩ := Howe.compact_average μ (T := left K) b.continuous left_continuous
  have := right_finite b hb
  refine ⟨A,Submodule.finiteDimensional_of_le (S₂ := Howe.orbit (right K) b) ?_,hA⟩
  rintro _ ⟨f,rfl⟩
  exact in_right_orbit μ b hb f _ (hA f)

end BMSZ.Theory.LeviExtension.CompactBase
