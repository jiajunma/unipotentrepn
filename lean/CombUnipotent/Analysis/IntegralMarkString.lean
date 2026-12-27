import CombUnipotent.Analysis.IntegralMarkWitness

/-! # Nondegeneracy and kernel of a single polarized Jordan string -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


variable {v : V} {m : ℕ} {b : ℂ}

/-- The generator is a top vector and the grade b labels the kernel end. -/
structure StringHead (C : ClassicalSpace V) (e : Module.End ℂ V) (m : ℕ)
    (b : ℂ) (v : V) : Prop where
  tangent : e ∈ C.p
  vanishes : (e^(m+1)) v = 0
  grade : C.S v = ((-1:ℂ)^m * b) • v
  anisotropic : C.B v ((e^m) v) ≠ 0

def stringSpan (e : Module.End ℂ V) (v : V) : Submodule ℂ V :=
  Submodule.span ℂ {z | ∃ n : ℕ, (e^n) v = z}

omit [FiniteDimensional ℂ V] in
theorem mem_string (e : Module.End ℂ V) (v : V) (n : ℕ) :
    (e^n) v ∈ stringSpan e v := Submodule.subset_span ⟨n,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem string_stable (e : Module.End ℂ V) (v : V) :
    ∀ x ∈ stringSpan e v, e x ∈ stringSpan e v := by
  change stringSpan e v ≤ (stringSpan e v).comap e
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  exact Submodule.mem_comap.mpr (by simpa only [pow_succ',mul_apply_eq_comp] using mem_string e v (n+1))

namespace StringHead

variable (u : StringHead C e m b v)
include u

omit [FiniteDimensional ℂ V] in
theorem nonzero : (e^m) v ≠ 0 := by
  intro h
  exact u.anisotropic (by rw [h,map_zero])

omit [FiniteDimensional ℂ V] in
theorem bottom : e ((e^m) v) = 0 := by
  rw [← mul_apply_eq_comp,← pow_succ',u.vanishes]

omit [FiniteDimensional ℂ V] in
theorem bottom_grade : C.S ((e^m) v) = b • (e^m) v := by
  rw [grade_pow u.tangent,u.grade,map_smul,smul_smul,← mul_assoc,neg_one_square,one_mul]

omit [FiniteDimensional ℂ V] in
theorem stable : ∀ x ∈ stringSpan e v, C.S x ∈ stringSpan e v := by
  change stringSpan e v ≤ (stringSpan e v).comap C.S
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [grade_pow u.tangent,u.grade,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_string e v n))

theorem kernel : ker e ⊓ stringSpan e v = ℂ ∙ ((e^m) v) := by
  have hl : stringSpan e v ≤ (ℂ ∙ v) ⊔ (stringSpan e v).map e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => exact (le_sup_left : (ℂ ∙ v) ≤ _ ) (by simp)
    | succ n =>
      exact (le_sup_right : (stringSpan e v).map e ≤ _ ) ⟨(e^n) v,mem_string _ _ _,by rw [pow_succ',mul_apply_eq_comp]⟩
  have hd := Submodule.finrank_mono hl
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v) ((stringSpan e v).map e)
  have hv : v ≠ 0 := fun hh ↦ u.nonzero (by rw [hh,map_zero])
  rw [finrank_span_singleton hv] at hr
  have hm := Parabolic.dim_image (stringSpan e v) e
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨mem_ker.mpr u.bottom,mem_string _ _ _⟩
  rw [finrank_span_singleton u.nonzero]
  omega

theorem isCompl (hn : IsNilpotent e) :
    IsCompl (stringSpan e v) (C.B.orthogonal (stringSpan e v)) := by
  have h0 (x : V) (hx : x ∈ stringSpan e v) (ho : ∀ y ∈ stringSpan e v, C.B y x = 0) :
      x = 0 := by
    obtain ⟨d,hd⟩ := hn
    have aux : (e^d) x = 0 := by rw [hd,LinearMap.zero_apply]
    clear hd
    induction d generalizing x with
    | zero => simpa using aux
    | succ d ih =>
      have h : e x = 0 := by
        apply ih _ (string_stable _ _ _ hx)
        · intro y hy
          simpa only [ho (e y) (string_stable _ _ _ hy),zero_add] using u.tangent.1 y x
        · rwa [pow_succ,mul_apply_eq_comp] at aux
      have hm : x ∈ ker e ⊓ stringSpan e v := ⟨mem_ker.mpr h,hx⟩
      rw [u.kernel,Submodule.mem_span_singleton] at hm
      obtain ⟨t,rfl⟩ := hm
      have hh := ho v (by simpa using mem_string e v 0)
      rw [BilinForm.smul_right] at hh
      rw [(mul_eq_zero.mp hh).resolve_right u.anisotropic,zero_smul]
  apply BilinForm.isCompl_orthogonal_of_restrict_nondegenerate (reflexive C)
  constructor
  · intro x hx
    exact Subtype.ext (h0 _ x.prop fun y hy ↦ (reflexive C) _ _ (hx ⟨y,hy⟩))
  · intro x hx
    exact Subtype.ext (h0 _ x.prop fun y hy ↦ hx ⟨y,hy⟩)

end StringHead

end BMSZ.ClassicalSpace.PolarOrbit
