import CombUnipotent.Analysis.IntegralLeviDual

/-! # Triviality of algebraic characters of the alternating factors -/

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
variable (hε : C.ε = -1)

omit [FiniteDimensional ℂ V] in
include hε in
theorem alternating (x : V) : C.B x x = 0 :=
  skew_diag (fun x y ↦ by rw [C.B_swap y x,hε,neg_one_mul]) x

def shear (hd : C.d = 1) (hε : C.ε = -1) (hg : C.S v = a • v) (c : ℂ) :
    C.complexK :=
  step (c := c) hd hg (by rw [hε,alternating hε];ring)

theorem shear_apply (c : ℂ) (x : V) :
    (shear hd hε hg c).val x = x + (c * C.B v x) • v := rfl

include hd hε hg in
theorem shear_trivial (h : AlgebraicOn χ) (c : ℂ) : χ (shear hd hε hg c) = 1 := by
  apply h.trivial
  refine ⟨2,?_⟩
  rw [pow_two]
  apply LinearMap.ext
  intro x
  let q := shear hd hε hg c
  change q.val (q.val x - x) - (q.val x - x) = 0
  rw [shear_apply,shear_apply,map_sub,map_add,map_smul,smul_eq_mul,alternating hε,
    mul_zero,add_zero,sub_self,mul_zero,zero_smul,add_zero,sub_self]

include hd hε hg in
theorem shear_first (p : C.complexK) (h : AlgebraicOn χ)
    (ha : a = 1 ∨ a = -1) (hn : p.val v ≠ v) :
    ∃ q : C.complexK, χ q = 1 ∧ fixed p ≤ fixed (q*p) ∧ C.B ((q*p).val v) v ≠ 0 := by
  by_cases he : C.B (p.val v) v = 0
  · obtain ⟨w,hw,hv,hv',hs⟩ := moving_dual hg p ha hn
    refine ⟨shear hd hε hw 1,shear_trivial hd hw hε h _,?_,?_⟩
    · intro x hx
      rw [mem_fixed]
      change (shear hd hε hw 1).val (p.val x) = x
      rw [shear_apply,mem_fixed.mp hx,hs x hx,mul_zero,zero_smul,add_zero]
    change C.B ((shear hd hε hw 1).val (p.val v)) v ≠ 0
    rw [shear_apply,BilinForm.add_left,he,zero_add,BilinForm.smul_left,one_mul]
    exact mul_ne_zero hv hv'
  exact ⟨1,map_one _,by rw [one_mul],by rw [one_mul];exact he⟩

include hd hε hg in
theorem shear_last (p : C.complexK) (h : AlgebraicOn χ) (hn : C.B (p.val v) v ≠ 0) :
    ∃ q : C.complexK, χ q = 1 ∧ fixed p < fixed (q*p) := by
  have h₀ : C.B (p.val v - v) (p.val v) ≠ 0 := by
    rw [BilinForm.sub_left,alternating hε,C.B_swap (p.val v) v,hε,neg_one_mul,zero_sub,neg_neg]
    exact hn
  let c := -1 / C.B (p.val v - v) (p.val v)
  let q := shear hd hε (diff_grade hg p) c
  have hv : v ∈ fixed (q*p) := by
    rw [mem_fixed]
    change q.val (p.val v) = v
    rw [shear_apply,div_mul_cancel₀ _ h₀,neg_one_smul,neg_sub,add_sub_cancel]
  refine ⟨q,shear_trivial hd _ hε h _,lt_of_le_of_ne ?_ ?_⟩
  · intro x hx
    rw [mem_fixed]
    change q.val (p.val x) = x
    rw [shear_apply,mem_fixed.mp hx,dual_fixed p v x hx,mul_zero,zero_smul,add_zero]
  intro he
  rw [← he] at hv
  exact hn (by rw [mem_fixed.mp hv,alternating hε])

include hd hε in
theorem symplectic (h : AlgebraicOn χ) : χ = 1 := by
  apply increase fixed
  intro p
  rcases fixed_or_move p with h₀|⟨v,a,ha,hg,hn⟩
  · left;rw [h₀,map_one,map_one]
  obtain ⟨q,hq,hl,hb⟩ := shear_first hd hg hε p h ha hn
  obtain ⟨z,hz,hu⟩ := shear_last hd hg hε (q*p) h hb
  exact Or.inr ⟨z*q,by rw [map_mul,hz,hq,mul_one];rfl,
    by rw [mul_assoc];exact lt_of_le_of_lt hl hu⟩

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
