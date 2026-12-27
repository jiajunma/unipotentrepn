import CombUnipotent.Analysis.QuotientDualFinite

/-! # A reproducing kernel of finite translation span -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [CompactSpace K] (dk : Measure K)
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

omit [Group K] in
theorem square_zero {f : K → ℂ} (hc : Continuous f)
    (hz : (∫ k, conj (f k) * f k ∂dk) = 0) : f = 0 := by
  simp_rw [Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal,
    Complex.ofReal_eq_zero] at hz
  funext a
  change f a = 0
  by_contra hn
  exact (lt_irrefl (0 : ℝ)) (hz ▸
    (hc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := dk) (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := a)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))

omit [Group K] in
theorem kernel_for (S : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ S]
    (hc : ∀ f ∈ S, Continuous f) (L : Module.Dual ℂ S) :
    ∃ f ∈ S, ∀ g : S, L g = ∫ k, conj (f k) * g.val k ∂dk := by
  have hi (f g : S) : Integrable (fun k ↦ conj (f.val k) * g.val k) dk :=
    ((hc _ f.property).star.mul (hc _ g.property)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : S →ₗ⋆[ℂ] Module.Dual ℂ S := {
    toFun f := {
      toFun g := ∫ k, conj (f.val k) * g.val k ∂dk
      map_add' g h := by
        simp only [Submodule.coe_add,Pi.add_apply,mul_add,integral_add (hi f g) (hi f h)]
      map_smul' c g := by
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm _ c,integral_const_mul] }
    map_add' f g := by
      ext w
      simp only [LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,Pi.add_apply,map_add,add_mul,
        integral_add (hi f w) (hi g w),LinearMap.add_apply]
    map_smul' c f := by
      ext w
      simp only [LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_smul_of_tower,Pi.smul_apply,
        smul_eq_mul,map_mul,mul_assoc,integral_const_mul,LinearMap.smul_apply] }
  have h : L ∈ LinearMap.range T := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    obtain ⟨g,rfl⟩ := (Module.evalEquiv ℂ S).surjective φ
    have hz : (∫ k, conj (g.val k) * g.val k ∂dk) = 0 :=
      ((LinearMap.range T).mem_dualAnnihilator _).mp hφ (T g) ⟨g,rfl⟩
    have hg : g = 0 := Subtype.ext (square_zero dk (hc _ g.property) hz)
    change L g = 0
    rw [hg,map_zero]
  obtain ⟨f,hf⟩ := h
  exact ⟨f,f.property,DFunLike.congr_fun hf.symm⟩

theorem kernel (S : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ S]
    (hc : ∀ f ∈ S, Continuous f) :
    ∃ f ∈ S, ∀ g ∈ S, g 1 = ∫ k, conj (f k) * g k ∂dk := by
  obtain ⟨f,hf,he⟩ := kernel_for dk S hc ((LinearMap.proj 1).comp S.subtype)
  exact ⟨f,hf,fun g hg ↦ he ⟨g,hg⟩⟩

variable {H U : Type*} [Group H] [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]

/-- The usual algebraic K-finiteness condition. -/
def FiniteOrbit (i : K → H) (σ : H → U →L[ℂ] U) (u : U) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k ↦ σ (i k) u))

variable [IsTopologicalAddGroup U]

theorem finite_reproduced (i : K →* H) (σ : H →* (U →L[ℂ] U))
    (u : U) (hc : Continuous fun k ↦ σ (i k) u) (hf : FiniteOrbit i σ u) :
    Reproduced dk i σ u := by
  let D := Submodule.span ℂ (Set.range fun k ↦ σ (i k) u)
  have : FiniteDimensional ℂ D := hf
  let T : (U →L[ℂ] ℂ) →ₗ[ℂ] (K → ℂ) :=
    ⟨⟨fun L k ↦ L (σ (i k) u),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let E : Module.Dual ℂ D →ₗ[ℂ] (K → ℂ) :=
    ⟨⟨fun L k ↦ L ⟨σ (i k) u,Submodule.subset_span (Set.mem_range_self k)⟩,
      fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  have hS : LinearMap.range T ≤ LinearMap.range E := by
    rintro _ ⟨L,rfl⟩
    exact ⟨L.toLinearMap.comp D.subtype,rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range T) := Submodule.finiteDimensional_of_le hS
  obtain ⟨_,⟨L,rfl⟩,he⟩ := kernel dk (LinearMap.range T) (by
    rintro _ ⟨P,rfl⟩
    exact P.continuous.comp hc)
  refine ⟨fun k ↦ conj (T L k),(L.continuous.comp hc).star,?_,fun P ↦ ?_⟩
  · let Z : D →ₗ⋆[ℂ] (K → ℂ) := {
      toFun w k := conj (L (σ (i k) w.val))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    have : FiniteDimensional ℂ (LinearMap.range Z) :=
      Module.Finite.of_surjective Z.rangeRestrict (LinearMap.range_eq_top.mp Z.range_rangeRestrict)
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Z)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨⟨σ (i k) u,Submodule.subset_span (Set.mem_range_self k)⟩,?_⟩
    funext a
    change conj (L (σ (i a) (σ (i k) u))) = conj (L (σ (i (a*k)) u))
    rw [map_mul,map_mul]
    rfl
  · have hu := he (T P) ⟨P,rfl⟩
    change P (σ (i 1) u) = _ at hu
    rw [map_one,map_one] at hu
    exact hu

end BMSZ.Analysis.QuotientDual
