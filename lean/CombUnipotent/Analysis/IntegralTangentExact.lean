import CombUnipotent.Analysis.IntegralTangentRank

/-! # Exactness of the full moment differential for regular descent -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

open BMSZ.Analysis.SectionTen.Moment
variable {xs : DualPart}

theorem naive_injective (hd : C.IsHoweDual D)
    (hx : HasColumns (C.momentLeft D f) xs) (hn : finrank ℂ W = xs.tail.sum) :
    ker (C.bilAdjoint D f) = ⊥ := by
  have h₁ := hx 1
  rw [powerRank,pow_one,List.drop_one] at h₁
  have h₂ : finrank ℂ (C.momentLeft D f).range ≤ finrank ℂ f.range :=
    rank_through f.rangeRestrict ((C.bilAdjoint D f).comp f.range.subtype)
  have h₃ := (C.bilAdjoint D f).finrank_range_add_finrank_ker
  rw [adjoint_rank hd] at h₃
  exact Submodule.finrank_eq_zero.mp (by omega)

omit [FiniteDimensional ℂ W] in
theorem derivative_onto (hd : C.IsHoweDual D)
    (hf : ker (C.bilAdjoint D f) = ⊥) {e : Module.End ℂ W} (he : e ∈ D.g) :
    ∃ b, derivative C D f b = e := by
  obtain ⟨q,hq⟩ := (C.bilAdjoint D f).exists_leftInverse_of_injective hf
  let b := (2 : ℂ)⁻¹ • e.comp q
  have hb (y : W) : b (C.bilAdjoint D f y) = (2 : ℂ)⁻¹ • e y := by
    rw [show b = _ from rfl,LinearMap.smul_apply,LinearMap.comp_apply,
      show q (C.bilAdjoint D f y) = y from DFunLike.congr_fun hq y]
  refine ⟨b,?_⟩
  ext y
  apply D.form_ext_right
  intro z
  change D.B z (b (C.bilAdjoint D f y) + f (C.bilAdjoint D b y)) = _
  rw [map_add,hb,← neg_neg (D.B z (f _)),← bilAdjoint_spec_left C D hd f,
    bilAdjoint_spec C D b,hb,map_smul,LinearMap.map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul]
  linear_combination -(1/2 : ℂ) * he z y

theorem lemma_8_19 (hd : C.IsHoweDual D)
    (hx : HasColumns (C.momentLeft D f) xs) (hn : finrank ℂ W = xs.tail.sum) :
    derivative C D f b = 0 ↔ OrbitDirections C.g D.g f (C.momentRight D f) b := by
  refine ⟨fun h ↦ ?_,derivative_zero⟩
  apply tangent_of_partner hd h D.g.zero_mem (Commute.zero_left _)
  intro y hy
  have hz : y = 0 := (naive_injective hd hx hn).le (mem_ker.mpr hy)
  rw [hz,map_zero,map_zero,map_zero,add_zero]

theorem lemma_8_20 (hd : C.IsHoweDual D) (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (he : xs.getD 0 0 = xs.getD 1 0) :
    derivative C D f b = 0 ↔ OrbitDirections C.g D.g f (C.momentRight D f) b := by
  have hk := rank_kernel hd hx hy he
  exact ⟨fun h ↦ tangent_extra hd h hk (kernel_le hx hk he),derivative_zero⟩

theorem full_exact (hd : C.IsHoweDual D) (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) :
    derivative C D f b = 0 ↔ OrbitDirections C.g D.g f (C.momentRight D f) b := by
  rcases h with hn | ⟨_,he⟩
  · exact lemma_8_19 hd hx hn
  exact lemma_8_20 hd hx hy he

end BMSZ.ClassicalSpace.MomentTangent
