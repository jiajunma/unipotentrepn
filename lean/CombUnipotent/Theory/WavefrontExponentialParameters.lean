import CombUnipotent.Theory.WavefrontExponentialDensity
import CombUnipotent.Theory.WavefrontExponentialPath

/-! # The real exponential chart in tangent parameters -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem conjugation_exists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃L[ℝ] orbitTangent C X) :
    ∃ g : E → C.realGroup, ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)) ∧
      conjugationParam g X 0 = chart X ∧
      ∀ v, fderiv ℝ (conjugationParam g X) 0 v = (A v).val := by
  obtain ⟨g,h₀,hg,hd⟩ := real_path ((orbitLift C X).comp A.toLinearEquiv.toLinearMap)
  refine ⟨g,hg,?_,?_⟩
  · rw [conjugationParam,h₀,groupConj_one]
  intro v
  unfold conjugationParam
  rw [groupConj_at_one hg h₀,hd,LinearEquiv.symm_apply_apply]
  exact orbitLift_right (A v)

theorem orbit_patch_exists {z : RealClasses C zs} (hx : chart X ∈ stratum z)
    {d : ℕ} (A : ModelSpace d ≃L[ℝ] orbitTangent C X) :
    ∃ p : OrbitPatch z, ∀ᶠ y in 𝓝 (chart X), y ∈ stratum z → y ∈ p.coord '' p.domain := by
  obtain ⟨g,hg,h₀,hd⟩ := conjugation_exists A
  have hs := conjugationParam_smooth X hg
  have ho (x : ModelSpace d) : conjugationParam g X x ∈ stratum z :=
    groupConj_stratum (g x) z ⟨_,hx⟩
  obtain ⟨S,hS,hi,hn⟩ := orbit_parameter hs h₀ ho A hd
  have hr : finrank ℝ (orbitTangent C X) = Fintype.card (Fin d) :=
    A.toLinearEquiv.finrank_eq.symm.trans (finrank_eq_card_basis (modelBasis d))
  exact ⟨⟨d,S,hS,conjugationParam g X,hs.continuous.measurable,hi,fun _ _ ↦ ho _,
    conjugationWeight (modelBasis d) g X,(conjugationWeight_continuous _ X hg).measurable,
    fun x _ ↦ conjugationParam_density _ X hg hr x⟩,hn⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
