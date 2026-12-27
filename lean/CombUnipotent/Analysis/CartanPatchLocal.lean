import CombUnipotent.Analysis.CartanPatchProjection

/-! # A local open map test inside a normed matrix algebra -/

noncomputable section
namespace BMSZ.Analysis.Polar
open Set Filter Topology

variable {G E B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]

/-- A matrix differential whose left translate contains all inverse
differences gives a genuinely open group chart at the given point. -/
theorem local_chart (ρ : G →* B) (hc : Continuous ρ) (hi : Function.Injective ρ)
    {f : E → G} {x : E} (hf : ContinuousAt f x)
    {L : E →L[ℝ] B} (hl : Function.Injective L)
    (hd : ∀ g, ∃ u, L u = ρ g - ρ g⁻¹)
    (hs : HasStrictFDerivAt (fun u ↦ ρ ((f x)⁻¹ * f u)) L x) :
    ∃ U ∈ 𝓝 x, InjOn f U ∧ ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hl)
  let P := LinearMap.toContinuousLinearMap p
  have hP (v : E) : P (L v) = v := DFunLike.congr_fun hp v
  obtain ⟨W,hw,h₁,hW⟩ := projection_injective ρ hc hi L P hP hd
  let a : G → G := fun g ↦ (f x)⁻¹ * g
  have ha : Continuous a := continuous_const.mul continuous_id
  let χ : G → E := P ∘ ρ ∘ a
  have hχ : Continuous χ := P.continuous.comp (hc.comp ha)
  have hls : P.comp L = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    ContinuousLinearMap.ext hP
  have he : HasStrictFDerivAt (χ ∘ f) (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x :=
    hls ▸ (P.hasStrictFDerivAt.comp x hs)
  let e := he.toOpenPartialHomeomorph (χ ∘ f)
  have ho : e.source ∈ 𝓝 x := e.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source
  have hv : a ⁻¹' W ∈ 𝓝 (f x) := (hw.preimage ha).mem_nhds (by simpa [a] using h₁)
  refine ⟨e.source ∩ (f ⁻¹' (a ⁻¹' W)), inter_mem ho (hf.preimage_mem_nhds hv),?_,?_⟩
  · exact fun u hu v hv h ↦ e.injOn hu.1 hv.1 (congrArg χ h)
  intro V hV hVo
  have hs : f '' V = (a ⁻¹' W) ∩ (χ ⁻¹' (e '' V)) := by
    ext g
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(hV hv).2,v,hv,rfl⟩
    · rintro ⟨hg,v,hv,he⟩
      exact ⟨v,hv,mul_left_cancel (hW (hV hv).2 hg he)⟩
  rw [hs]
  exact (hw.preimage ha).inter
    ((e.isOpen_image_of_subset_source hVo (hV.trans inter_subset_left)).preimage hχ)

end BMSZ.Analysis.Polar
