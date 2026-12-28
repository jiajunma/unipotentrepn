import CombUnipotent.Theory.WavefrontExponentialCentered

/-! # Velocities at the identity are in the real Lie algebra -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → C.realGroup}

theorem image_derivative {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (K : Submodule ℝ F) {φ : E → F}
    (hd : DifferentiableAt ℝ φ x) (h : ∀ t, φ t ∈ K) (v : E) :
    fderiv ℝ φ x v ∈ K := by
  let A := K.subtypeL.comp K.orthogonalProjectionOnto
  have he : A ∘ φ = φ := by
    ext1 t
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨φ t,h t⟩ : K))
  have hf := A.hasFDerivAt.comp x hd.hasFDerivAt
  rw [he] at hf
  rw [hf.fderiv]
  exact (K.orthogonalProjectionOnto (fderiv ℝ φ x v)).prop

theorem groupVelocity_real (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t))) (hx : g x = 1)
    (v : E) : fderiv ℝ (fun t ↦ groupMatrix (g t)) x v ∈ realLie C := by
  have he (t : E) : groupMatrix (g t) - groupMatrix (g t)⁻¹ ∈ realLie C := by
    rw [groupMatrix,groupMatrix,← map_sub]
    change RealElement C (chart.symm (chart _))
    rw [LinearEquiv.symm_apply_apply]
    exact group_skew (g t)
  have hd := hg.differentiable one_ne_zero x
  have hi := (groupInverse_contDiff hg).differentiable one_ne_zero x
  have hm := image_derivative (realLie C) (hd.sub hi) he v
  rw [fderiv_sub hd hi] at hm
  change fderiv ℝ (fun t ↦ groupMatrix (g t)) x v -
    fderiv ℝ (fun t ↦ groupMatrix (g t)⁻¹) x v ∈ realLie C at hm
  rw [groupInverse_at_one hg hx,
    sub_neg_eq_add,← two_smul ℝ] at hm
  exact (Submodule.smul_mem_iff _ (by norm_num : (2 : ℝ) ≠ 0)).mp hm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
