import CombUnipotent.Theory.WavefrontKPreserve

/-! # Differentiating a change of compact frames in the parabolic quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → C.compactGroup} {z : E}

omit [FiniteDimensional ℂ V] in
theorem flagOf_eq_iff_stabilizer (k l : C.compactGroup) :
    flagOf P k = flagOf P l ↔ k⁻¹ * l ∈ compactFix C P := by
  rw [compactFix_iff]
  have h := flagOf_mul_iff (P := P) k⁻¹ k l
  rw [inv_mul_cancel] at h
  have e : flagOf P (1 : C.compactGroup) = P := Submodule.map_id P
  rw [e] at h
  exact h.symm.trans eq_comm

/-- Differentiate f⁻¹g along the compact stabilizer. Its right
logarithmic derivative must preserve the reference subspace. -/
theorem frame_change (v : E) (a b : realLie C)
    (hf : DifferentiableAt ℝ (fun t ↦ compactMatrix (f t)) z)
    (hg : DifferentiableAt ℝ (fun t ↦ compactMatrix (g t)) z)
    (ha : fderiv ℝ (fun t ↦ compactMatrix (f t)) z v =
      matrixMul (compactMatrix (f z)) a.val)
    (hb : fderiv ℝ (fun t ↦ compactMatrix (g t)) z v =
      matrixMul (compactMatrix (g z)) b.val)
    (e : ∀ᶠ t in 𝓝 z, flagOf P (f t) = flagOf P (g t)) :
    compactConj ((f z)⁻¹ * g z) b.val - a.val ∈ parabolicLie C P := by
  have hm : ∀ᶠ t in 𝓝 z, matrixMul (compactMatrix (f t)⁻¹) (compactMatrix (g t))
      ∈ preservingFlag P := by
    filter_upwards [e] with t ht
    rw [← compactMatrix_mul]
    exact preservingFlag_compact ((flagOf_eq_iff_stabilizer _ _).mp ht)
  have d := linear_derivative_mem _ (matrixMul_differentiable (compactInverse_diff hf) hg) hm v
  rw [matrixMul_derivative (compactInverse_diff hf) hg,compactInverse_deriv hf v a ha,hb] at d
  let k := (f z)⁻¹ * g z
  have hk : k ∈ compactFix C P := (flagOf_eq_iff_stabilizer _ _).mp e.self_of_nhds
  have hm' : matrixMul (compactMatrix k) b.val - matrixMul a.val (compactMatrix k)
      ∈ preservingFlag P := by
    unfold k
    rw [compactMatrix_mul]
    simpa only [matrixMul,map_neg,map_sub,LinearEquiv.symm_apply_apply,neg_mul,
      mul_assoc,sub_eq_add_neg] using d
  refine ⟨(realLie C).sub_mem (compactConj_real k b) a.prop,?_⟩
  intro x hx
  have hk' : k.val.symm ∈ fixSpace P := (fixSpace P).inv_mem hk
  have h₀ := hm' (k.val.symm x) ((hk' x).mpr hx)
  change chart.symm (chart (k.val.conj (chart.symm b.val)) - a.val) x ∈ P
  rw [map_sub,LinearEquiv.symm_apply_apply,LinearMap.sub_apply]
  simp only [map_sub,matrixMul,compactMatrix,LinearEquiv.symm_apply_apply,
    LinearMap.sub_apply,mul_apply_eq_comp,LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h₀
  exact h₀

end BMSZ.Theory.WavefrontRow.Incidence.Germs
