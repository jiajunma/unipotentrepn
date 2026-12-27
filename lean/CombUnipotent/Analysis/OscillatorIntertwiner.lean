import CombUnipotent.Analysis.OscillatorWeightsTensor

/-!
# Recovering weight multiplicities from an intertwining map
-/

noncomputable section
namespace BMSZ.Analysis.Weights
open Module

variable {I J U : Type*} [Fintype I] [Fintype J] [Fintype U]

variable {𝕜 : Type*} [Field 𝕜]

/-- Every linear change of coordinates admits a bijection along nonzero entries. -/
theorem transversal (F : (I → 𝕜) ≃ₗ[𝕜] (J → 𝕜)) [DecidableEq I] :
    ∃ σ : I ≃ J, ∀ i, F (Pi.single i 1) (σ i) ≠ 0 := by
  let e : I ≃ J := Fintype.equivOfCardEq (by simpa only [finrank_pi] using F.finrank_eq)
  let A := F.trans (LinearEquiv.funCongrLeft 𝕜 𝕜 e)
  have h : (LinearMap.toMatrix' A.toLinearMap).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_left_inverse (B := LinearMap.toMatrix' A.symm.toLinearMap)
    rw [← LinearMap.toMatrix'_comp,LinearEquiv.symm_comp,LinearMap.toMatrix'_id]
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ.trans e,fun i ↦ ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs) i (Finset.mem_univ _)
  rw [LinearMap.toMatrix'_apply] at hi
  exact hi

/-- Similar diagonal maps have the same list of entries, with multiplicity.
This also handles fixed spaces and coincident Cartan coordinates. -/
theorem match_diagonal (a : I → 𝕜) (b : J → 𝕜) (F : (I → 𝕜) ≃ₗ[𝕜] (J → 𝕜))
    (h : ∀ x j, F (a * x) j = b j * F x j) :
    ∃ σ : I ≃ J, ∀ i, a i = b (σ i) := by
  classical
  obtain ⟨σ,hσ⟩ := transversal F
  refine ⟨σ,fun i ↦ mul_right_cancel₀ (hσ i) ?_⟩
  have hi : a * Pi.single i 1 = a i • Pi.single i (1 : 𝕜) := by
    ext j
    by_cases he : j = i
    · simp [he]
    · simp [Pi.single_eq_of_ne he]
  simpa only [hi,map_smul,Pi.smul_apply,smul_eq_mul] using h (Pi.single i 1) (σ i)

end BMSZ.Analysis.Weights
