import CombUnipotent.Analysis.IntegralMarkTraceAd

/-! # The polarized differential has nondegenerate trace image -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


variable {b : V →ₗ[ℂ] W}

def differential (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :
    (V →ₗ[ℂ] W) →ₗ[ℂ] Module.End ℂ W where
  toFun b := derivative C D f b
  map_add' x y := by
    ext z
    simp only [derivative,LinearMap.add_apply,LinearMap.comp_apply,map_add]
    abel
  map_smul' r x := by
    ext z
    simp only [derivative,LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply,
      LinearMap.add_apply,smul_add]

def tangentImage (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :=
  (C.polarization D).map (differential C D f)

omit [FiniteDimensional ℂ W] in
theorem adjoint_compact (hq : q ∈ D.g) :
    C.bilAdjoint D (q ∘ₗ f) = -(C.bilAdjoint D f ∘ₗ q) := by
  ext x
  simpa only [variation,LinearMap.zero_comp,LinearMap.comp_zero,LinearMap.zero_apply,LinearMap.neg_apply,LinearMap.comp_apply,sub_zero,
    zero_sub] using var_adjoint (f := f) C.g.zero_mem hq x

theorem trace_derivative (hd : C.IsHoweDual D) (hq : q ∈ D.g) (f b : V →ₗ[ℂ] W) :
    C.d * LinearMap.trace ℂ W (derivative C D f b * q) =
      2 * C.homB D b (q ∘ₗ f) := by
  have h := C.homB_swap D hd b (q ∘ₗ f)
  rw [homB_apply,adjoint_compact hq,neg_comp,map_neg,mul_neg,neg_inj] at h
  rw [derivative,add_mul,Module.End.mul_eq_comp,Module.End.mul_eq_comp,map_add,mul_add,
    LinearMap.comp_assoc,LinearMap.comp_assoc,trace_comp_comm' _ b,trace_comp_comm' _ f,
    h,LinearMap.comp_assoc,← C.homB_apply,two_mul]

theorem trace_annihilator (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hq : q ∈ D.p) (h : ∀ y ∈ tangentImage C D f, LinearMap.trace ℂ W (y*q) = 0) :
    ∀ x, q (f x) = 0 := by
  have hm : q ∘ₗ f ∈ C.polarization D := by
    apply (C.orthogonal_polarization D hd _).mp
    intro b hb
    have ht := trace_derivative hd hq.1 f b
    rw [h (derivative C D f b) ⟨b,hb,rfl⟩,mul_zero] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)
  intro x
  have ht := (C.mem_polarization_iff D hd _).mp hm (C.S x)
  rw [C.S_sq,LinearMap.comp_apply,LinearMap.comp_apply,hq.2,
    (C.mem_polarization_iff D hd _).mp hf,C.S_sq,map_neg,neg_neg] at ht
  exact (smul_eq_zero.mp (show (2:ℂ) • q (f x) = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr ht)).resolve_left (by norm_num)

theorem image_perfect (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) :
    Perfect (tangentImage C D f) := by
  intro q hq ht
  obtain ⟨b,hb,hb'⟩ := hq
  change derivative C D f b = q at hb'
  have hp : q ∈ D.p := hb' ▸ derivative_mem hd hf hb
  have hh := trace_annihilator hd hf hp ht
  have hu (y : W) : q y ∈ ker (C.bilAdjoint D f) := by
    rw [ker_adjoint]
    rintro _ ⟨x,rfl⟩
    simpa only [hh x,BilinForm.zero_left,zero_add] using hp.1 (f x) y
  ext y
  obtain ⟨x,z,hx,hz,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hk).codisjoint y
  obtain ⟨x,rfl⟩ := hx
  rw [map_add,hh,zero_add,LinearMap.zero_apply]
  apply Submodule.disjoint_def.mp (C.isCompl_range_ker_bilAdjoint D f hk).disjoint _ _ (hu z)
  refine ⟨C.bilAdjoint D b z,?_⟩
  rw [← hb',derivative,LinearMap.add_apply,LinearMap.comp_apply,mem_ker.mp hz,map_zero,zero_add]
  rfl

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
