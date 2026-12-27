import CombUnipotent.Analysis.IntegralLeviOrthogonal

/-! # Choosing a dual vector annihilating the fixed space -/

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

omit [FiniteDimensional ℂ V]

theorem dual_fixed (p : C.complexK) (v : V) (x : V) (hx : x ∈ fixed p) :
    C.B (p.val v - v) x = 0 := by
  have he := isometry p v x
  rw [mem_fixed.mp hx] at he
  rw [BilinForm.sub_left,he,sub_self]

include hg in
theorem moving_dual (p : C.complexK) (ha : a = 1 ∨ a = -1) (hn : p.val v ≠ v) :
    ∃ y : V, C.S y = (C.d*a) • y ∧ C.B y (p.val v) ≠ 0 ∧ C.B y v ≠ 0 ∧
      ∀ x ∈ fixed p, C.B y x = 0 := by
  obtain ⟨z,hz,h⟩ := pick_dual (diff_grade hg p) ha (sub_ne_zero.mpr hn)
  let y := p.val z - z
  have hy : C.S y = (C.d*a) • y := diff_grade hz p
  have h₀ : C.B y (p.val v) ≠ 0 := by
    intro he
    change C.B (p.val z - z) (p.val v) = 0 at he
    rw [BilinForm.sub_left,isometry,sub_eq_zero] at he
    apply h
    rw [C.B_swap z _,BilinForm.sub_right,he,sub_self,mul_zero]
  let w := p.val.symm y
  have hw : C.S w = (C.d*a) • w := by
    change C.S ((p⁻¹).val y) = (C.d*a) • (p⁻¹).val y
    rw [grade,hy,map_smul]
  have h₁ : C.B w v ≠ 0 := by
    rw [← isometry p]
    rw [show p.val w = y from p.val.apply_symm_apply _]
    exact h₀
  have fy (x : V) (hx : x ∈ fixed p) : C.B y x = 0 := dual_fixed p z x hx
  have fw (x : V) (hx : x ∈ fixed p) : C.B w x = 0 := by
    rw [← isometry p,show p.val w = y from p.val.apply_symm_apply _,mem_fixed.mp hx,fy x hx]
  by_cases e : C.B y v = 0
  · by_cases f : C.B w (p.val v) = 0
    · exact ⟨y+w,by rw [map_add,hy,hw,smul_add],
        by rw [BilinForm.add_left,f,add_zero];exact h₀,
        by rw [BilinForm.add_left,e,zero_add];exact h₁,
        fun x hx ↦ by rw [BilinForm.add_left,fy x hx,fw x hx,add_zero]⟩
    exact ⟨w,hw,f,h₁,fw⟩
  exact ⟨y,hy,h₀,e,fy⟩

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
