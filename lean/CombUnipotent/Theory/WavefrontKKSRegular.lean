import CombUnipotent.Theory.WavefrontKKSPositive

/-! # An open orbit chart with positive continuous weight -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

structure KKSChart (z : RealClasses C zs) extends OrbitPatch z where
  target : Set (Chart V)
  open_target : IsOpen target
  image_eq : coord '' domain = target ∩ stratum z
  read : Chart V → ModelSpace dim
  smooth_read : ∀ y ∈ target, DifferentiableAt ℝ read y
  left : Set.LeftInvOn read coord domain
  positive : ∀ x ∈ domain, 0 < weight x
  continuous_weight : Continuous weight

theorem kksChart_exists {z : RealClasses C zs} (hx : chart X ∈ stratum z)
    {d : ℕ} (A : ModelSpace d ≃L[ℝ] orbitTangent C X) :
    ∃ p : KKSChart z, chart X ∈ p.target := by
  obtain ⟨g,hg,h₀,hd⟩ := conjugation_exists A
  have hs := conjugationParam_smooth X hg
  have ho (x : ModelSpace d) : conjugationParam g X x ∈ stratum z :=
    groupConj_stratum (g x) z ⟨_,hx⟩
  have hr : finrank ℝ (orbitTangent C X) = Fintype.card (Fin d) :=
    A.toLinearEquiv.finrank_eq.symm.trans (finrank_eq_card_basis (modelBasis d))
  have hw := conjugationWeight_continuous (modelBasis d) X hg
  have hm := conjugationParam_density (modelBasis d) X hg hr
  have hX : RealElement C X := by
    obtain ⟨hX,_,_⟩ := hx
    rwa [LinearEquiv.symm_apply_apply] at hX
  have hw' := (hm 0).pos_of_basis hX A h₀ hd
  let L := (orbitTangent C X).orthogonalProjectionOnto
  have hl : HasFDerivAt (L ∘ conjugationParam g X) A.toContinuousLinearMap 0 := by
    have he : A.toContinuousLinearMap = L.comp (fderiv ℝ (conjugationParam g X) 0) := by
      ext1 v
      change A v = L (fderiv ℝ (conjugationParam g X) 0 v)
      rw [hd]
      exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
    rw [he]
    exact L.hasFDerivAt.comp 0 ((hs.differentiable one_ne_zero) 0).hasFDerivAt
  obtain ⟨U,hu,hn,hp⟩ := orbit_projection_inj hx
  obtain ⟨S,T,r,hS,hT,hT₀,hwS,he,hr',hi⟩ := parameter_chart L A hs hl ho hu
    (h₀.symm ▸ hn) hp ((isOpen_lt (continuous_const (y := (0 : ℝ))) hw).mem_nhds hw')
  rw [h₀] at hT₀
  exact ⟨⟨⟨d,S,hS,_,hs.continuous.measurable,hi.injOn,fun _ _ ↦ ho _,
    _,hw.measurable,fun x _ ↦ hm x⟩,T,hT,he,r,hr',hi,fun _ h ↦ hwS h,hw⟩,hT₀⟩

theorem kks_atlas (z : RealClasses C zs) (x : Chart V) (hx : x ∈ stratum z) :
    ∃ p : KKSChart z, x ∈ p.target := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  let d := finrank ℝ (orbitTangent C X)
  have he : finrank ℝ (ModelSpace d) = d := by simp [ModelSpace]
  exact kksChart_exists hx (ContinuousLinearEquiv.ofFinrankEq he)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
