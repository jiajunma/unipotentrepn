import CombUnipotent.Analytic.UnitModel

/-! # Neighborhoods of the identity and the differential of the unit exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exp_open_near_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {U : Set R} (hU : U ∈ 𝓝 (0 : R)) :
    unitExp '' U ∈ 𝓝 (1 : Rˣ) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have h : HasStrictFDerivAt (NormedSpace.exp : R → R)
      (↑(ContinuousLinearEquiv.refl ℂ R) : R →L[ℂ] R) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  have hr : NormedSpace.exp '' U ∈ 𝓝 (1 : R) := by
    rw [← (show NormedSpace.exp (0 : R) = 1 by simp),
      ← h.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hU
  have hc : ContinuousAt (fun u : Rˣ => (u : R)) 1 := by
    fun_prop
  refine Filter.mem_of_superset (hc.preimage_mem_nhds hr) ?_
  rintro u ⟨x, hx, he⟩
  exact ⟨x, hx, Units.ext he⟩

theorem unit_exp_discrete_kernel {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    ∃ U ∈ 𝓝 (0 : R), ∀ x ∈ U, unitExp x = 1 → x = 0 := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have h : HasStrictFDerivAt (NormedSpace.exp : R → R) (↑(ContinuousLinearEquiv.refl ℂ R) : R →L[ℂ] R) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  let e := h.toOpenPartialHomeomorph NormedSpace.exp
  have h0 : (0 : R) ∈ e.source := h.mem_toOpenPartialHomeomorph_source (f := NormedSpace.exp)
  refine ⟨e.source, e.open_source.mem_nhds h0, fun x hx hxu => ?_⟩
  have hxexp : NormedSpace.exp x = NormedSpace.exp (0 : R) := by
    rw [NormedSpace.exp_zero]
    exact congrArg Units.val hxu
  exact e.injOn hx h0 hxexp

theorem unit_exp_deriv_line {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (x : R) :
    HasDerivAt (fun t : ℂ => (↑(unitExp (t • x)) : R)) x 0 := by
  have h : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℂ R) ((0 : ℂ) • x) := by
    rw [zero_smul]
    exact hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := R)
  change HasDerivAt (fun t : ℂ => NormedSpace.exp (t • x)) x 0
  simpa only [Function.comp_def, one_smul, ContinuousLinearMap.id_apply] using
    h.comp_hasDerivAt (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const x)

end BMSZ.Counting.Analytic
