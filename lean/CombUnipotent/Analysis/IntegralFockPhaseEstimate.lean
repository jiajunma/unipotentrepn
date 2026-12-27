import CombUnipotent.Analysis.IntegralFockReflection

/-! # A uniform first-order bound for the phase matrices -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

namespace Line
variable (P : Line D)

omit [FiniteDimensional ℂ E] in
theorem tangent (x : Phase l) (i : Fin l × Bool) :
    HasDerivAt (fun t ↦ D.act (P.phase t) x i) (realPart (D.e.symm (P.Z (D.vec x))) i) 0 := by
  let L := (LinearMap.proj (R := ℂ) i).comp D.e.symm.toLinearMap
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (P.diff (D.vec x) L)

def firstMatrix : Phase l →L[ℝ] Phase l :=
  LinearMap.toContinuousLinearMap (realPart.comp
    (((D.e.symm.toLinearMap.comp (P.Z.comp D.e.toLinearMap)).restrictScalars ℝ).comp inc))

def quotientMatrix (t : ℝ) : Phase l →L[ℝ] Phase l :=
  LinearMap.toContinuousLinearMap (t⁻¹ • (D.act (P.phase t) - LinearMap.id))

omit [FiniteDimensional ℂ E] in
theorem op_limit : Tendsto P.quotientMatrix (𝓝[≠] 0) (𝓝 P.firstMatrix) := by
  let e : (Phase l →L[ℝ] Phase l) ≃L[ℝ] Fin (finrank ℝ (Phase l)) → Phase l :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : Phase l ≃L[ℝ] Phase l)).trans (ContinuousLinearEquiv.piRing _)
  suffices h : ∀ x, Tendsto (fun t ↦ P.quotientMatrix t x) (𝓝[≠] 0) (𝓝 (P.firstMatrix x)) by
    rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
    exact tendsto_pi_nhds.mpr fun i ↦ h _
  intro x
  rw [(PiLp.homeomorph 2 (fun _ : Fin l × Bool ↦ ℝ)).isInducing.tendsto_nhds_iff]
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (P.tangent x i).tendsto_slope_zero
  simp only [P.zero,D.act_one,zero_add] at h
  exact h

omit [FiniteDimensional ℂ E] in
theorem uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[≠] 0, ∀ x : Phase l,
      ‖D.act (P.phase t) x - x‖ ≤ |t| * M * ‖x‖ := by
  let M := ‖P.firstMatrix‖ + 1
  refine ⟨M,by unfold M; positivity,?_⟩
  filter_upwards [P.op_limit.norm.eventually (gt_mem_nhds
    (show ‖P.firstMatrix‖ < M by unfold M; linarith)),self_mem_nhdsWithin] with t ht hn x
  have h : ‖P.quotientMatrix t‖ < M := ht
  have he := (P.quotientMatrix t).le_opNorm x
  change ‖t⁻¹ • (D.act (P.phase t) x - x)‖ ≤ _ at he
  rw [norm_smul,Real.norm_eq_abs,abs_inv] at he
  rw [mul_assoc]
  exact (inv_mul_le_iff₀ (abs_pos.mpr (show t ≠ 0 from hn))).mp
    (he.trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _)))

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
