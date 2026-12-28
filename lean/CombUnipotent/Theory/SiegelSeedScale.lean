import CombUnipotent.Theory.SiegelSeedLevi

/-! # The split torus scaling a pair of complementary isotropic planes -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C)
open Real (exp)

def scale (t : ℝ) : End ℂ V :=
  (exp (-t) : ℂ) • (1 : End ℂ V) + ((exp t : ℂ) - exp (-t)) • D.proj

theorem scale_X (t : ℝ) {x : V} (hx : x ∈ D.X) : D.scale t x = (exp t : ℂ) • x := by
  simp only [scale,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,D.proj_X hx]
  rw [← add_smul,add_sub_cancel]

theorem scale_Y (t : ℝ) {y : V} (hy : y ∈ D.Y) : D.scale t y = (exp (-t) : ℂ) • y := by
  simp only [scale,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,D.proj_Y hy,
    smul_zero,add_zero]

theorem scale_mul (a b : ℝ) (v : V) : D.scale a (D.scale b v) = D.scale (a+b) v := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  simp only [map_add,D.scale_X _ hx,D.scale_Y _ hy,map_smul,smul_smul,neg_add,
    Real.exp_add,Complex.ofReal_mul,mul_comm]

theorem scale_zero (v : V) : D.scale 0 v = v := by simp [scale]

theorem scale_J (t : ℝ) (v : V) : C.J (D.scale t v) = D.scale t (C.J v) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  rw [map_add,D.scale_X _ hx,D.scale_Y _ hy,map_add,map_smulₛₗ,map_smulₛₗ,
    Complex.conj_ofReal,Complex.conj_ofReal,map_add C.J,map_add,D.scale_X _ (D.stable _ hx),
    D.scale_Y _ (D.stableY hy)]

theorem scale_B (t : ℝ) (v w : V) : C.B (D.scale t v) (D.scale t w) = C.B v w := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  obtain ⟨z,hz,s,hs,rfl⟩ := D.decompose w
  have hp : (exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [map_add,D.scale_X _ hx,D.scale_Y _ hy,D.scale_X _ hz,D.scale_Y _ hs,
    map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,D.null x hx z hz,D.nullY hy hs,
    Real.exp_neg,Complex.ofReal_inv,mul_zero,inv_mul_cancel_left₀ hp,mul_inv_cancel_left₀ hp,
    add_zero,zero_add]

def dilate (t : ℝ) : C.realGroup :=
  ⟨⟨D.scale t,D.scale (-t),
      fun x ↦ (D.scale_mul (-t) t x).trans (by rw [neg_add_cancel,D.scale_zero]),
      fun x ↦ (D.scale_mul t (-t) x).trans (by rw [add_neg_cancel,D.scale_zero])⟩,D.scale_B t,D.scale_J t⟩

theorem dilate_mul (a b : ℝ) : D.dilate a * D.dilate b = D.dilate (a+b) :=
  Subtype.ext (LinearEquiv.ext (D.scale_mul a b))

theorem dilate_zero : D.dilate 0 = 1 := Subtype.ext (LinearEquiv.ext D.scale_zero)

theorem dilate_cont (v : V) (f : V →ₗ[ℂ] ℂ) : Continuous fun t ↦ f ((D.dilate t).val v) := by
  change Continuous fun t ↦ f (D.scale t v)
  simp only [scale,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  fun_prop

end Frame

end BMSZ.Theory.SiegelSeed
