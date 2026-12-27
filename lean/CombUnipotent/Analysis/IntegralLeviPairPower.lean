import CombUnipotent.Analysis.IntegralLeviTransitive

/-! # The character on arbitrary rank-one transformations in paired grades -/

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

include hd in
theorem choose_scale (h : AlgebraicOn χ) : ∃ k : ℤ, ∀ (v w : V)
    (hv : C.S v = v) (hw : C.S w = -w) (e : C.B w v = 1) (z : ℂˣ),
    χ (scalePair hd hv hw e z) = z.val^k := by
  by_cases ht : ∃ v w, C.S v = v ∧ C.S w = -w ∧ C.B w v = 1
  · obtain ⟨v,w,hv,hw,e⟩ := ht
    obtain ⟨k,hk⟩ := scale_power hd hv hw e h
    exact ⟨k,fun _ _ hz hy he z ↦ (scale_constant hd hz hy χ hv hw he e z).trans (hk z)⟩
  exact ⟨0,fun v w hv hw e _ ↦ (ht ⟨v,w,hv,hw,e⟩).elim⟩

variable (e : a+b+a*b*C.B w v=0)

omit [FiniteDimensional ℂ V] in
include e in
theorem pair_scalar : (1+a*C.B w v) * (1+b*C.B w v) = 1 := by
  linear_combination C.B w v * e

theorem pair_unipotent (h : C.B w v=0) :
    IsNilpotent ((changePair hd hv hw e).val.toLinearMap - 1) := by
  refine ⟨2,?_⟩
  rw [pow_two]
  apply LinearMap.ext
  intro x
  let p := changePair hd hv hw e
  change p.val (p.val x - x) - (p.val x - x) = 0
  rw [pair_apply,pair_apply,BilinForm.sub_left,BilinForm.add_left,
    BilinForm.add_left,BilinForm.smul_left,BilinForm.smul_left,
    BilinForm.sub_right,BilinForm.add_right,BilinForm.add_right,
    BilinForm.smul_right,BilinForm.smul_right,minus_zero hd hw hw,plus_zero hd hv hv,h]
  simp

include hd hv hw in
theorem pair_normalize (h : C.B w v ≠ 0) (e : a+b+a*b*C.B w v=0) :
    ∃ (u : V) (hu : C.S u = -u) (h₀ : C.B u v = 1) (z : ℂˣ),
      z.val = 1+a*C.B w v ∧ changePair hd hv hw e = scalePair hd hv hu h₀ z := by
  let u := (C.B w v)⁻¹ • w
  have hu : C.S u = -u := by unfold u;rw [map_smul,hw,smul_neg]
  have h₀ : C.B u v = 1 := by unfold u;rw [BilinForm.smul_left,inv_mul_cancel₀ h]
  let z : ℂˣ := ⟨1+a*C.B w v,1+b*C.B w v,pair_scalar e,(mul_comm _ _).trans (pair_scalar e)⟩
  refine ⟨u,hu,h₀,z,rfl,?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [pair_apply,scale_apply,← Units.val_inv_eq_inv_val,
    show z.val = 1+a*C.B w v from rfl,show (z⁻¹).val = 1+b*C.B w v from rfl]
  unfold u
  rw [BilinForm.smul_left,smul_smul]
  rw [show (1+a*C.B w v - 1) * ((C.B w v)⁻¹ * C.B w x) =
    a * C.B w x by field_simp;ring,
    show (1+b*C.B w v-1) * C.B x v * (C.B w v)⁻¹ = b * C.B x v by field_simp;ring]

include hd in
theorem pair_power (h : AlgebraicOn χ) : ∃ k : ℤ, ∀ (v w : V)
    (hv : C.S v = v) (hw : C.S w = -w) (a b : ℂ) (e : a+b+a*b*C.B w v=0),
    χ (changePair hd hv hw e) = powerDet C 1 k (changePair hd hv hw e) := by
  obtain ⟨k,hk⟩ := choose_scale hd h
  refine ⟨k,fun v w hv hw a b e ↦ ?_⟩
  change _ = gradeDet C _ 1 ^ k
  rw [pair_det]
  by_cases he : C.B w v = 0
  · rw [h.trivial (pair_unipotent hd hv hw e he),he,mul_zero,add_zero,one_zpow]
  obtain ⟨u,hu,h₀,z,hz,hp⟩ := pair_normalize hd hv hw he e
  rw [hp,hk _ _ hv hu h₀ z,hz]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
