import CombUnipotent.Analysis.IntegralLeviElementary

/-! # Orthogonal reflections in the two graded factors -/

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
variable (hε : C.ε = 1) (hv : C.B v v ≠ 0)

omit [FiniteDimensional ℂ V] in
include hε in
theorem symmetric (x y : V) : C.B x y = C.B y x := by
  rw [C.B_swap y x,hε,one_mul]

def reflect (hd : C.d = 1) (hε : C.ε = 1) (hg : C.S v = a • v) (hv : C.B v v ≠ 0) :
    C.complexK :=
  step (c := -2 / C.B v v) hd hg (by rw [hε,div_mul_cancel₀ _ hv];ring)

theorem reflect_apply (x : V) :
    (reflect hd hε hg hv).val x = x + (-2 / C.B v v * C.B v x) • v := rfl

theorem reflect_grade (b : ℂ) :
    gradeDet C (reflect hd hε hg hv).val b = if a = b then -1 else 1 := by
  unfold gradeDet
  split
  next h =>
    subst b
    rw [det_rank_one (grade_stable _ _) (Module.End.mem_eigenspace_iff.mpr hg)
      ((-2 / C.B v v) • C.B v) (fun x _ ↦ rfl),LinearMap.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ hv]
    ring
  next h =>
    apply detOn_id
    intro x hx
    rw [reflect_apply,perp hd hg (Module.End.mem_eigenspace_iff.mp hx) h,mul_zero,
      zero_smul,add_zero]

theorem reflect_square : reflect hd hε hg hv * reflect hd hε hg hv = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change (reflect hd hε hg hv).val ((reflect hd hε hg hv).val x) = x
  rw [reflect_apply,reflect_apply,map_add,map_smul,smul_eq_mul,add_assoc,← add_smul,
    show -2 / C.B v v * C.B v x +
      -2 / C.B v v * (C.B v x + -2 / C.B v v * C.B v x * C.B v v) = 0 by
        field_simp;ring,zero_smul,add_zero]

theorem reflect_value (χ : C.complexK →* ℂ) :
    χ (reflect hd hε hg hv) = 1 ∨ χ (reflect hd hε hg hv) = -1 := by
  apply sq_eq_one_iff.mp
  rw [pow_two,← map_mul,reflect_square,map_one]

theorem reflect_conj (χ : C.complexK →* ℂ) (p : C.complexK) (hw : C.B w w ≠ 0)
    (hu : C.S w = a • w) (hc : c ≠ 0) (hp : p.val v = c • w) :
    χ (reflect hd hε hg hv) = χ (reflect hd hε hu hw) := by
  have h : p * reflect hd hε hg hv = reflect hd hε hu hw * p := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change p.val ((reflect hd hε hg hv).val x) = (reflect hd hε hu hw).val (p.val x)
    rw [reflect_apply,reflect_apply,map_add,map_smul,hp,smul_smul]
    have he := isometry p v v
    have hf := isometry p v x
    rw [hp,BilinForm.smul_left,BilinForm.smul_right] at he
    rw [hp,BilinForm.smul_left] at hf
    congr 2
    rw [← he,← hf]
    field_simp
  apply mul_left_cancel₀ (char_nonzero χ p)
  rw [← map_mul,h,map_mul,mul_comm]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
