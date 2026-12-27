import CombUnipotent.Analysis.Positive
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Simultaneous reproduction of a finite family of K-finite vectors

The same continuous scalar kernel works for all components. The argument uses
only finiteness and full support of the measure, including the case of Haar
probability on a compact subgroup.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory
open scoped ComplexConjugate

section
variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem reproduce_at (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [FiniteDimensional ℂ E] (f : X → E) (hf : Continuous f) (x : X) :
    ∃ κ : C(X, ℂ), (∫ t, κ t • f t ∂μ) = f x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hi (κ : C(X, ℂ)) : Integrable (fun t ↦ κ t • f t) μ :=
    (κ.continuous.smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : C(X, ℂ) →ₗ[ℂ] E :=
    { toFun := fun κ ↦ ∫ t, κ t • f t ∂μ
      map_add' := fun κ η ↦ by
        simp only [add_apply, add_smul, integral_add (hi κ) (hi η)]
      map_smul' := fun c κ ↦ by
        simp only [smul_apply, smul_assoc, integral_smul, RingHom.id_apply] }
  change f x ∈ LinearMap.range T
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let L := φ.toContinuousLinearMap
  have hc : Continuous (fun t ↦ L (f t)) := L.continuous.comp hf
  let κ : C(X, ℂ) := ⟨fun t ↦ conj (L (f t)), hc.star⟩
  have hz : L (∫ t, κ t • f t ∂μ) = 0 :=
    (((LinearMap.range T).mem_dualAnnihilator φ).mp hφ) (T κ) ⟨κ, rfl⟩
  rw [← L.integral_comp_comm (hi κ)] at hz
  have he (t : X) : L (κ t • f t) = ((‖L (f t)‖^2 : ℝ) : ℂ) := by
    rw [map_smul, smul_eq_mul, Complex.ofReal_pow]
    exact Complex.conj_mul' _
  simp only [he, integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  change L (f x) = 0
  by_contra h
  have hp : 0 < ∫ t, ‖L (f t)‖ ^ 2 ∂μ :=
    (hc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := x)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  exact hp.ne' hz

end

variable {G Q : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {r : ℕ}

/-- The same scalar kernel simultaneously reproduces all vectors in a finite family. -/
theorem reproduce_common (τ : Action G Q) (hc : ∀ v, Continuous fun g ↦ τ g v)
    (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsOpenPosMeasure]
    (v : Fin r → Q) (hv : ∀ i, KFinite K τ (v i)) :
    ∃ κ : C(K, ℂ), ∀ i, (∫ k, κ k • τ (k : G) (v i) ∂dk) = v i := by
  let U (i : Fin r) := Submodule.span ℂ (Set.range fun k : K ↦ τ (k : G) (v i))
  have hU (i : Fin r) : FiniteDimensional ℂ (U i) := hv i
  let f (k : K) (i : Fin r) : U i :=
    ⟨τ (k : G) (v i), Submodule.subset_span (Set.mem_range_self k)⟩
  have hf : Continuous f :=
    continuous_pi fun i ↦ ((hc (v i)).comp continuous_subtypeVal).subtype_mk _
  obtain ⟨κ, hk⟩ := reproduce_at dk f hf 1
  refine ⟨κ, fun i ↦ ?_⟩
  let L : (∀ i, ↥(U i)) →L[ℂ] Q := (U i).subtypeL.comp (ContinuousLinearMap.proj i)
  have hi : Integrable (fun k ↦ κ k • f k) dk :=
    (κ.continuous.smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := congrArg L hk
  rw [← L.integral_comp_comm hi] at h
  simp only [map_smul] at h
  change (∫ k, κ k • τ (k : G) (v i) ∂dk) = τ (1 : G) (v i) at h
  rw [map_one] at h
  exact h

/-- Componentwise version for use with independent matrix coefficient tests. -/
theorem reproduce (τ : Action G Q) (hc : ∀ v, Continuous fun g ↦ τ g v)
    (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsOpenPosMeasure]
    (v : Fin r → Q) (hv : ∀ i, KFinite K τ (v i)) :
    ∃ κ : Fin r → C(K, ℂ), ∀ i, (∫ k, κ i k • τ (k : G) (v i) ∂dk) = v i := by
  obtain ⟨κ, hk⟩ := reproduce_common τ hc dk v hv
  exact ⟨fun _ ↦ κ, hk⟩

end BMSZ.Analysis.Positive
