import CombUnipotent.Analysis.IntegralLeviInduction

/-! # Homogeneous vectors and single-rank isometries on the graded space -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment
variable {B : Subgroup (V ≃ₗ[ℂ] V)}
  {χ θ : C.complexK →* ℂ} {p q : C.complexK}
variable {v w z : V} {a b c : ℂ}
  (hd : C.d = 1) (hg : C.S v = a • v)

section
omit [FiniteDimensional ℂ V]

theorem split (C : ClassicalSpace V) (x : V) :
    ∃ u v : V, C.S u = u ∧ C.S v = -v ∧ x = u + v := by
  refine ⟨(2⁻¹:ℂ) • (x+C.S x),(2⁻¹:ℂ) • (x-C.S x),?_,?_,?_⟩
  · rw [map_smul,map_add,C.S_sq,add_comm]
  · rw [map_smul,map_sub,C.S_sq,← smul_neg,neg_sub]
  rw [← smul_add,add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem isometry (p : C.complexK) (x y : V) : C.B (p.val x) (p.val y) = C.B x y :=
  (C.mem_complexK.mp p.prop).1 x y

theorem grade (p : C.complexK) (x : V) : C.S (p.val x) = p.val (C.S x) :=
  (C.mem_complexK.mp p.prop).2 x

theorem fixed_or_move (p : C.complexK) :
    p = 1 ∨ ∃ (x : V) (a : ℂ), (a = 1 ∨ a = -1) ∧ C.S x = a • x ∧ p.val x ≠ x := by
  by_cases h : ∀ x : V, ∀ a : ℂ, a = 1 ∨ a = -1 → C.S x = a • x → p.val x = x
  · left
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change p.val x = x
    obtain ⟨u,v,hu,hv,rfl⟩ := split C x
    rw [map_add,h u 1 (.inl rfl) (hu.trans (one_smul _ _).symm),
      h v (-1) (.inr rfl) (hv.trans (neg_one_smul _ _).symm)]
  push Not at h
  exact Or.inr h

include hg in
theorem form_grade (x : V) : C.B v (C.S x) = (C.d*a) * C.B v x := by
  have h := C.S_move v x
  rw [hg,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  rw [mul_assoc,h,← mul_assoc,C.d_sq,one_mul]

include hg in
theorem pick_dual (ha : a = 1 ∨ a = -1) (hv : v ≠ 0) :
    ∃ z, C.S z = (C.d*a) • z ∧ C.B v z ≠ 0 := by
  have hn : ¬ ∀ u, C.B v u = 0 := fun h ↦ hv (C.nondegenerate.1 v h)
  obtain ⟨u,hu⟩ := not_forall.mp hn
  have h : C.d*a * (C.d*a) = 1 := by
    rw [mul_mul_mul_comm,C.d_sq,one_mul]
    rcases ha with rfl|rfl <;> simp
  refine ⟨_,grade_project C h u,?_⟩
  rw [map_add,map_smul,smul_eq_mul,form_grade hg,← mul_assoc,h,one_mul,
    ← two_mul]
  exact mul_ne_zero two_ne_zero hu

include hd hg in
theorem perp (hw : C.S w = b • w) (hab : a ≠ b) : C.B v w = 0 := by
  have h := form_grade hg w
  rw [hd,one_mul,hw,map_smul,smul_eq_mul] at h
  by_contra hn
  exact hab (mul_right_cancel₀ hn h.symm)

def rankOne (C : ClassicalSpace V) (v : V) (c : ℂ) : Module.End ℂ V :=
  LinearMap.id + (c • C.B v).smulRight v

theorem rankOne_apply (C : ClassicalSpace V) (v x : V) (c : ℂ) :
    rankOne C v c x = x + (c * C.B v x) • v := rfl

theorem rankOne_form (ht : c * (C.ε + 1 + c * C.B v v) = 0) (x y : V) :
    C.B (rankOne C v c x) (rankOne C v c y) = C.B x y := by
  rw [rankOne_apply,rankOne_apply,BilinForm.add_left,BilinForm.add_right,
    BilinForm.add_right,BilinForm.smul_left,BilinForm.smul_left,
    BilinForm.smul_right,BilinForm.smul_right,C.B_swap v x]
  linear_combination C.B v x * C.B v y * ht
end

def make (C : ClassicalSpace V) (f : Module.End ℂ V)
    (hb : ∀ x y, C.B (f x) (f y) = C.B x y)
    (hs : ∀ x, C.S (f x) = f (C.S x)) : C.complexK :=
  ⟨LinearEquiv.ofInjectiveEndo f ((injective_iff_map_eq_zero _).mpr (by
    intro x hx
    apply C.nondegenerate.1
    intro y
    rw [← hb,hx,map_zero,LinearMap.zero_apply])), C.mem_complexK.mpr ⟨hb,hs⟩⟩

def step (hd : C.d = 1) (hg : C.S v = a • v) (ht : c * (C.ε + 1 + c * C.B v v) = 0) :
    C.complexK := make C (rankOne C v c) (rankOne_form ht) (fun x ↦ by
  rw [rankOne_apply,rankOne_apply,map_add,map_smul,hg,form_grade hg,hd,one_mul,
    smul_smul,mul_assoc,mul_comm (C.B v x) a])

theorem step_apply (ht : c * (C.ε + 1 + c * C.B v v) = 0) (x : V) :
    (step hd hg ht).val x = x + (c * C.B v x) • v := rfl

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
