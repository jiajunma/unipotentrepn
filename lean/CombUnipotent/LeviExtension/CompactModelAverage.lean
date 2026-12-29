import CombUnipotent.Analysis.OpenCellInductionPicture

/-! # Compact averaging and the full equivariance test -/

namespace BMSZ.Theory.LeviExtension
open BMSZ.Analysis.OpenCell.Frechet MeasureTheory
open scoped Classical

variable {K V W : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]

theorem chart_orbit_expansion
    [FiniteDimensional ℂ V]
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    (k : K) (v : V) :
  R k (a (T k⁻¹ v)) = ∑ i, (Module.finBasis ℂ V).repr (T k⁻¹ v) i • R k (a (Module.finBasis ℂ V i)) := by
  conv_lhs => rw [← (Module.finBasis ℂ V).sum_repr (T k⁻¹ v)]
  simp only [map_sum, map_smul]

theorem chart_coordinate_continuous [ContinuousSMul ℂ W]
    [TopologicalSpace K] [ContinuousInv K]
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    (hr : ∀ w, Continuous fun k ↦ R k w)
    (ht : ∀ v (l : V →ₗ[ℂ] ℂ), Continuous fun k ↦ l (T k v))
    (l : V →ₗ[ℂ] ℂ) (v w : V) :
  Continuous fun k ↦ l (T k⁻¹ v) • R k (a w) := by
  exact ((ht v l).comp continuous_inv).smul (hr (a w))

theorem chart_average_add
    [SeparatingDual ℂ W]
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    [MeasurableSpace K] (dk : Measure K)
    (p : V → W)
    (h : ∀ v, Represents dk (fun k ↦ R k (a (T k⁻¹ v))) (p v))
    (v w : V) :
  p (v + w) = p v + p w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_add, (h (v + w) L).2, (h v L).2, (h w L).2]
  simp only [map_add]
  rw [integral_add (h v L).1 (h w L).1]

theorem chart_average_smul
    [SeparatingDual ℂ W]
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    [MeasurableSpace K] (dk : Measure K)
    (p : V → W)
    (h : ∀ v, Represents dk (fun k ↦ R k (a (T k⁻¹ v))) (p v))
    (c : ℂ) (v : V) :
  p (c • v) = c • p v := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_smul, (h (c • v) L).2, (h v L).2]
  simp only [map_smul, smul_eq_mul, integral_const_mul]

theorem chart_translate_average
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    (k g : K) (v : V) :
  R (g*k) (a (T (g*k)⁻¹ (T g v))) = R g (R k (a (T k⁻¹ v))) := by
  have he : T (g * k)⁻¹ (T g v) = T k⁻¹ v := by
    change (T (g * k)⁻¹ * T g) v = T k⁻¹ v
    rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [he, map_mul]
  rfl

theorem chart_average_intertwines
    [SeparatingDual ℂ W]
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    [MeasurableSpace K] (dk : Measure K)
    (p : V → W)
    (h : ∀ v, Represents dk (fun k ↦ R k (a (T k⁻¹ v))) (p v))
    [MeasurableMul K] [dk.IsMulLeftInvariant]
    (he : ∀ k g v, R (g*k) (a (T (g*k)⁻¹ (T g v))) = R g (R k (a (T k⁻¹ v))))
    (g : K) (v : V) :
  p (T g v) = R g (p v) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr ?_
  intro L
  calc
    L (p (T g v)) = ∫ k, L (R k (a (T k⁻¹ (T g v)))) ∂dk :=
      (h (T g v) L).2
    _ = ∫ k, (L.comp (R g)) (R k (a (T k⁻¹ v))) ∂dk := by
      rw [← integral_mul_left_eq_self (μ := dk)
        (fun k ↦ L (R k (a (T k⁻¹ (T g v))))) g]
      refine congrArg (fun F : K → ℂ => ∫ k, F k ∂dk) ?_
      funext k
      simp only [ContinuousLinearMap.comp_apply]
      rw [he k g v]
    _ = (L.comp (R g)) (p v) := (h v (L.comp (R g))).2.symm
    _ = L (R g (p v)) := by
      rw [ContinuousLinearMap.comp_apply]

end BMSZ.Theory.LeviExtension
