import CombUnipotent.Theory.WavefrontSecantInverse

/-! # A full-rank parameter map covers an orbit neighbourhood -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem orbit_parameter {z : RealClasses C zs} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : E → Chart V} (hφ : ContDiff ℝ 1 φ)
    (hx : φ 0 = chart X) (ho : ∀ p, φ p ∈ stratum z)
    (A : E ≃L[ℝ] orbitTangent C X) (ha : ∀ v, fderiv ℝ φ 0 v = (A v).val) :
    ∃ S : Set E, IsOpen S ∧ Set.InjOn φ S ∧ ∀ᶠ y in 𝓝 (chart X), y ∈ stratum z → y ∈ φ '' S := by
  obtain ⟨U,hu,hm,hp⟩ := orbit_projection_inj (z := z) (X := X) (hx ▸ ho 0)
  let L := (orbitTangent C X).orthogonalProjectionOnto
  have hs : HasStrictFDerivAt (L ∘ φ) A.toContinuousLinearMap 0 := by
    have h := L.hasStrictFDerivAt.comp (0 : E)
      (hφ.contDiffAt.hasStrictFDerivAt ((hφ.differentiable one_ne_zero) 0).hasFDerivAt one_ne_zero)
    have he : A.toContinuousLinearMap = L.comp (fderiv ℝ φ 0) := by
      ext1 v
      change A v = L (fderiv ℝ φ 0 v)
      rw [ha]
      exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
    rw [he]
    exact h
  rw [← hx]
  exact parameter_inverse L A hφ.continuous hs ho hu (hx.symm ▸ hm) hp

end BMSZ.Theory.WavefrontRow.Incidence.Germs
