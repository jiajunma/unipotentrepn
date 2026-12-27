import CombUnipotent.Analysis.IntegralMarkString

/-! # Block isometries and determinants of string reflections -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


variable {A U : Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
theorem grade_complement (ha : ∀ x ∈ A, C.S x ∈ A) :
    ∀ y ∈ C.B.orthogonal A, C.S y ∈ C.B.orthogonal A := by
  intro y hy x hx
  have h := BilinForm.mem_orthogonal_iff.mp hy _ (ha x hx)
  rw [C.S_move] at h
  exact (mul_eq_zero.mp h).resolve_left (by rcases C.d_cases with h|h <;> simp [h])

theorem extend_block (ha : ∀ x ∈ A, C.S x ∈ A)
    (hc : IsCompl A (C.B.orthogonal A)) (u : Module.End ℂ V)
    (hu : ∀ x ∈ A, u x ∈ A) (hs : ∀ x ∈ A, C.S (u x) = u (C.S x))
    (hb : ∀ x ∈ A, ∀ y ∈ A, C.B (u x) (u y) = C.B x y) :
    ∃ g ∈ C.complexK, (∀ x ∈ A, g x = u x) ∧ (∀ x ∈ C.B.orthogonal A, g x = x) := by
  let p := A.projection _ hc
  let w := u ∘ₗ p + (LinearMap.id - p)
  have hl (x : V) (hx : x ∈ A) : w x = u x := by
    have h : p x = x := Submodule.projection_apply_left hc ⟨x,hx⟩
    simp [w,h]
  have hr (x : V) (hx : x ∈ C.B.orthogonal A) : w x = x := by
    have h : p x = 0 := Submodule.projection_apply_right hc ⟨x,hx⟩
    simp [w,h]
  have hxy (x y : V) (hx : x ∈ A) (hy : y ∈ C.B.orthogonal A) : C.B x y = 0 :=
    BilinForm.mem_orthogonal_iff.mp hy _ hx
  have hyx (x y : V) (hx : x ∈ C.B.orthogonal A) (hy : y ∈ A) : C.B x y = 0 :=
    (reflexive C) _ _ (hxy _ _ hy hx)
  have hp (x y : V) : C.B (w x) (w y) = C.B x y := by
    obtain ⟨x,a,hx,ha',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
    obtain ⟨y,b,hy,hb',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint y
    rw [map_add w,map_add w,hl _ hx,hr _ ha',hl _ hy,hr _ hb']
    simp only [BilinForm.add_left,BilinForm.add_right,hb _ hx _ hy,hxy _ _ (hu _ hx) hb',
      hyx _ _ ha' (hu _ hy),hxy _ _ hx hb',hyx _ _ ha' hy]
  have hi : Function.Injective w := by
    apply ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    exact C.nondegenerate.1 _ fun y ↦ by rw [← hp,mem_ker.mp hx,map_zero,LinearMap.zero_apply]
  refine ⟨LinearEquiv.ofInjectiveEndo w hi,C.mem_complexK.mpr ⟨hp,?_⟩,hl,hr⟩
  intro x
  change C.S (w x) = w (C.S x)
  obtain ⟨x,a,hx,ha',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
  rw [map_add w,map_add C.S,map_add C.S,map_add w,hl _ hx,hr _ ha',hl _ (ha x hx),
    hr _ (grade_complement ha _ ha'),hs _ hx]

structure Reflection (A : Submodule ℂ V) (C : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) : Prop where
  compl : IsCompl A (C.B.orthogonal A)
  compact : g ∈ C.complexK
  neg : ∀ x ∈ A, g x = -x
  pos : ∀ x ∈ C.B.orthogonal A, g x = x

theorem reflection_exists (ha : ∀ x ∈ A, C.S x ∈ A)
    (hc : IsCompl A (C.B.orthogonal A)) :
    ∃ g, Reflection A C g := by
  obtain ⟨g,hg,hl,hr⟩ := extend_block ha hc (-LinearMap.id)
    (fun x hx ↦ A.neg_mem hx) (fun x _ ↦ map_neg C.S x)
    (fun x _ y _ ↦ by simp)
  exact ⟨g,hc,hg,hl,hr⟩

namespace Reflection

variable (u : Reflection A C g)
include u

omit [FiniteDimensional ℂ V] in
theorem central (he : e ∈ C.p) (ha : ∀ x ∈ A, e x ∈ A) : Central C e g := by
  refine ⟨(C.mem_complexK.mp u.compact).2,?_⟩
  intro x
  obtain ⟨x,a,hx,ha',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp u.compl.codisjoint x
  have hb : e a ∈ C.B.orthogonal A := by
    intro y hy
    simpa only [BilinForm.mem_orthogonal_iff.mp ha' _ (ha y hy),zero_add] using he.1 y a
  rw [map_add g,map_add e,map_add e,map_add g,u.neg _ hx,u.pos _ ha',u.neg _ (ha x hx),
    u.pos _ hb,map_neg]

theorem det (hu : Stable g U) :
    detOn g U = (-1:ℂ)^(finrank ℂ (U ⊓ A : Submodule ℂ V)) := by
  have hs : Stable g (U ⊓ A) :=
    hu.inf fun x h ↦ by rw [u.neg x h]; exact A.neg_mem h
  have ht : ∀ x ∈ U ⊓ C.B.orthogonal A, g x = x := fun x h ↦ u.pos x h.2
  have hz : Stable g (U ⊓ C.B.orthogonal A) := fun x h ↦ (ht x h).symm ▸ h
  have hn : hs.auto.toLinearMap = (-1:ℂ) • LinearMap.id := by
    ext x
    exact (u.neg _ x.prop.2).trans (neg_one_smul ℂ x.val).symm
  rw [detOn_split hu hs hz inf_le_left inf_le_left
    (u.compl.disjoint.mono inf_le_right inf_le_right),detOn_id ht,hs.det,hn,det_smul,det_id,
    mul_one,mul_one]
  intro x hx
  obtain ⟨x,a,hx',ha',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp u.compl.codisjoint x
  have h := U.sub_mem hx (hu _ hx)
  rw [map_add,u.neg _ hx',u.pos _ ha',add_sub_add_right_eq_sub,sub_neg_eq_add,← two_smul ℂ] at h
  have hh : x ∈ U := by simpa using U.smul_mem (2⁻¹ : ℂ) h
  exact ⟨x,⟨hh,hx'⟩,a,⟨by simpa using U.sub_mem hx hh,ha'⟩,rfl⟩

end Reflection

end BMSZ.ClassicalSpace.PolarOrbit
