import CombUnipotent.Analysis.IntegralLeviPaired

/-! # The rank-one torus in a pair of complementary grades -/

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
variable {v w z y : V} {a b c : ℂ} (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w)

variable (he : C.B w v = 1)

def scalePair (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w)
    (he : C.B w v = 1) (z : ℂˣ) : C.complexK :=
  changePair (a := z.val - 1) (b := z.val⁻¹ - 1) hd hv hw (by
    rw [he];have := Units.ne_zero z;field_simp;ring)

theorem scale_apply (r : ℂˣ) (x : V) :
    (scalePair hd hv hw he r).val x = x +
      ((r.val-1)*C.B w x) • v + ((r.val⁻¹-1)*C.B x v) • w :=
  pair_apply hd hv hw _ x

theorem scale_plus (r : ℂˣ) (hy : C.S y = y) :
    (scalePair hd hv hw he r).val y = y + ((r.val-1)*C.B w y) • v :=
  pair_plus hd hv hw _ hy

theorem scale_minus (r : ℂˣ) (hy : C.S y = -y) :
    (scalePair hd hv hw he r).val y = y + ((r.val⁻¹-1)*C.B y v) • w :=
  pair_minus hd hv hw _ hy

def scaleTorus (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w)
    (he : C.B w v = 1) : ℂˣ →* C.complexK where
  toFun := scalePair hd hv hw he
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp [scale_apply]
  map_mul' r t := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    let q := scalePair hd hv hw he
    change (q (r*t)).val x = (q r).val ((q t).val x)
    obtain ⟨u,y,hu,hy,rfl⟩ := split C x
    rw [map_add,map_add,map_add]
    congr 1
    · rw [scale_plus hd hv hw he _ hu,scale_plus hd hv hw he _ hu,map_add,map_smul,
        scale_plus hd hv hw he _ hu,scale_plus hd hv hw he _ hv,he]
      simp only [Units.val_mul,mul_one]
      module
    rw [scale_minus hd hv hw he _ hy,scale_minus hd hv hw he _ hy,map_add,map_smul,
      scale_minus hd hv hw he _ hy,scale_minus hd hv hw he _ hw,he]
    simp only [Units.val_mul,mul_inv,mul_one]
    module

theorem scale_torus : Torus (scaleTorus hd hv hw he) := by
  intro φ
  let r := φ (plusMap C v w)
  let t := φ (minusMap C v w)
  refine ⟨φ 1 - r - t,r,t,fun u ↦ ?_⟩
  change φ (1 + (u.val-1) • plusMap C v w + (u.val⁻¹-1) • minusMap C v w) = _
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold r t
  ring

include hd hv hw he in
theorem scale_power (h : AlgebraicOn χ) : ∃ k : ℤ, ∀ z : ℂˣ,
    χ (scalePair hd hv hw he z) = z.val^k :=
  h.torus (scale_torus hd hv hw he)

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
