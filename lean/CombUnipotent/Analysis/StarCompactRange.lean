import CombUnipotent.Analysis.StarCompactSource

/-! # Finite vectors in the closure of an intertwiner image -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {K H : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K → H}
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V}
  {τ : H → W →L[ℂ] W} {ρ : H → Z →L[ℂ] Z}

omit [TopologicalSpace K] [MeasurableSpace K] in
theorem inverse_kernel {κ : K → ℂ} (h : FiniteKernel κ) : FiniteKernel (fun k ↦ κ k⁻¹) := by
  let S := OpenCell.Kernels.span κ
  have : FiniteDimensional ℂ S := h
  let T : Module.Dual ℂ S →ₗ[ℂ] (K → ℂ) :=
    ⟨⟨fun L k ↦ L ⟨_,OpenCell.Kernels.translate κ k⁻¹⟩,
      fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  apply OpenCell.Kernels.of_finite (S := LinearMap.range T) (Module.Finite.iff_fg.mp inferInstance)
  intro a
  refine ⟨(LinearMap.proj a⁻¹).comp S.subtype,?_⟩
  funext k
  change κ (a⁻¹ * k⁻¹) = κ (k*a)⁻¹
  rw [mul_inv_rev]

theorem reproduced_inverse {i : K →* H} [ContinuousInv K] [MeasurableInv K] [dk.IsInvInvariant]
    {w : W} (h : Reproduced dk i τ w) : Reproduced dk (fun k ↦ (i k)⁻¹) τ w := by
  obtain ⟨κ,hκ,hf,he⟩ := h
  refine ⟨fun k ↦ κ k⁻¹,hκ.comp continuous_inv,inverse_kernel hf,fun L ↦ ?_⟩
  rw [he]
  have ha : ∀ k, i k⁻¹ = (i k)⁻¹ := by exact fun k ↦ map_inv i k
  simpa only [ha] using (integral_inv_eq_self (fun k ↦ κ k * L (τ (i k) w)) dk).symm

theorem reproduced_mem_range
    (c : QuotientDual.Paired τ ρ C) (hW : Admissible dk i τ)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) π {κ | Continuous κ})
    (hb : Accepts dk i ρ {κ | Continuous κ})
    (he : ∀ h x, f (π h x) = τ h (f x)) {w : W} (hw : w ∈ closure (Set.range f))
    (hr : Reproduced dk (fun k ↦ (i k)⁻¹) τ w) :
    w ∈ Set.range f := by
  obtain ⟨κ,hκ,hf,h⟩ := hr
  obtain ⟨S,hS,hv⟩ := hW κ hκ hf
  obtain ⟨w',hw',he'⟩ := hv w
  have eq : w = w' := by
    apply sub_eq_zero.mp
    apply c.left
    intro z
    let L : W →L[ℂ] ℂ := ⟨C.flip z,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact (h L).trans (he' L).symm
  have hs : w ∈ S := eq.symm ▸ hw'
  change w ∈ LinearMap.range f.toLinearMap
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  obtain ⟨z,hz⟩ := c.interpolate S L
  obtain ⟨a,ha'⟩ := hb κ hκ z
  have hm (y y' : W)
      (hy : ∀ P : W →L[ℂ] ℂ, P y' = ∫ k, κ k * P (τ (i k)⁻¹ y) ∂dk) :
      C y a = C y' z := by
    let P : Z →L[ℂ] ℂ := ⟨C y,c.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let Q : W →L[ℂ] ℂ := ⟨C.flip z,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
    change P a = Q y'
    rw [ha',hy]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦
      congrArg (κ k * ·) (c.adjoint (i k) y z))
  have ht : Set.range f ⊆ {y | C y a = 0} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨x',hx'⟩ := ha κ hκ x
    obtain ⟨v,hv,hv'⟩ := hv (f x)
    have hxv : v = f x' := by
      apply sub_eq_zero.mp
      apply c.left
      intro u
      let M : W →L[ℂ] ℂ := ⟨C.flip u,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
      rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
      change M v = (M.comp f) x'
      rw [hv',hx']
      simp only [ContinuousLinearMap.comp_apply,he]
    change C (f x) a = 0
    rw [hm (f x) v hv',hz _ hv,hxv]
    exact ((LinearMap.range f.toLinearMap).mem_dualAnnihilator _).mp hL (f x') ⟨x',rfl⟩
  rw [← hz _ hs,← hm w w h]
  exact closure_minimal ht (isClosed_eq
    (c.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const) hw
end BMSZ.Analysis.StarExact
