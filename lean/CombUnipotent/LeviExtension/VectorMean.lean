import CombUnipotent.LeviExtension.DoubleDualMean
import CombUnipotent.LeviExtension.ValueBasis

/-! # The vector mean on all finite-span families -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

/-- A scalar functional extends to a linear map on all vector-valued
functions, with the coordinate formula for each finite-span function.
The identity uses no topology or finite basis of the ambient space. -/
theorem vector_mean {H : Type} (U : Type) [AddCommGroup U] [Module ℂ U]
    (R : Dual ℂ (H → ℂ)) :
    ∃ M : (H → U) →ₗ[ℂ] U, ∀ y : H → U,
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range y)) →
      ∀ l : Dual ℂ U, l (M y) = R (fun h ↦ l (y h)) := by
  let e := Dual.eval ℂ U
  obtain ⟨d, hd⟩ := e.exists_leftInverse_of_injective (Basis.ofVectorSpace ℂ U).eval_ker
  refine ⟨d.comp (doubleDualMean R), fun y hy l ↦ ?_⟩
  obtain ⟨n, a, t, ht⟩ := Effective.value_basis (𝕜 := ℂ) y
  let c (i : Fin n) : H → ℂ := fun h ↦ t i (y h)
  let v := ∑ i, R (c i) • y (a i)
  have hv (p : Dual ℂ U) : p v = R (fun h ↦ p (y h)) := by
    have hp : (fun h ↦ p (y h)) = ∑ i, p (y (a i)) • c i := by
      funext h
      rw [Finset.sum_apply, ht h, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    dsimp only [v]
    rw [hp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hu : doubleDualMean R y = e v := LinearMap.ext fun p ↦ (hv p).symm
  have he : d (e v) = v := DFunLike.congr_fun hd v
  rw [LinearMap.comp_apply, hu, he]
  exact hv l

end BMSZ.Theory.LeviExtension.CompactBase
