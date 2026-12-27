import CombUnipotent.Analysis.IntegralLeviScale

/-! # Transitivity on ordered pairs of dual graded vectors -/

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

omit [FiniteDimensional ℂ V] in
theorem pair_relation (hv : C.B w v ≠ 0) (hz : C.B w z ≠ 0) :
    (C.B w v)⁻¹ + -(C.B w z)⁻¹ + (C.B w v)⁻¹ * -(C.B w z)⁻¹ * C.B w (z-v) = 0 := by
  rw [map_sub]
  field_simp
  ring

include hd hv hw in
theorem send_plus (hz : C.S z = z) (h₁ : C.B w v ≠ 0) (h₂ : C.B w z ≠ 0) :
    ∃ q : C.complexK, q.val v = z ∧
      ∀ x : V, C.S x = x → C.B w x = 0 → q.val x = x := by
  let q := changePair hd (show C.S (z-v) = z-v by rw [map_sub,hv,hz])
    hw (pair_relation h₁ h₂)
  refine ⟨q,?_,?_⟩
  · rw [pair_plus _ _ _ _ hv,inv_mul_cancel₀ h₁,one_smul,add_sub_cancel]
  intro x hx he
  rw [pair_plus _ _ _ _ hx,he,mul_zero,zero_smul,add_zero]

include hd hv hw in
theorem send_pair (hz : C.S z = z) (hy : C.S y = -y) (h₁ : C.B w v = 1)
    (h₂ : C.B y z = 1) :
    ∃ p : C.complexK, p.val v = z ∧ p.val w = y := by
  obtain ⟨u,hu,hv',hz'⟩ : ∃ u, C.S u = -u ∧ C.B u v ≠ 0 ∧ C.B u z ≠ 0 := by
    by_cases hwz : C.B w z = 0
    · by_cases hyv : C.B y v = 0
      · exact ⟨w+y,by rw [map_add,hw,hy,neg_add],
          by rw [BilinForm.add_left,h₁,hyv,add_zero];exact one_ne_zero,
          by rw [BilinForm.add_left,h₂,hwz,zero_add];exact one_ne_zero⟩
      exact ⟨y,hy,hyv,h₂.symm ▸ one_ne_zero⟩
    exact ⟨w,hw,h₁.symm ▸ one_ne_zero,hwz⟩
  obtain ⟨p,hp,_⟩ := send_plus hd hv hu hz hv' hz'
  have hp' : C.B (p.val w) z = 1 := by rw [← hp,isometry,h₁]
  have hr : C.S (p.val w) = -p.val w := by rw [grade,hw,map_neg]
  have hs : C.S (y-p.val w) = -(y-p.val w) := by rw [map_sub,hy,hr];abel
  have h₀ : C.B (y-p.val w) z = 0 := by rw [BilinForm.sub_left,h₂,hp',sub_self]
  let q := changePair (a := -1) (b := 1) hd hz hs (by rw [h₀];ring)
  refine ⟨q*p,?_,?_⟩
  · change q.val (p.val v) = z
    rw [hp,pair_plus _ _ _ _ hz,h₀,mul_zero,zero_smul,add_zero]
  change q.val (p.val w) = y
  rw [pair_minus _ _ _ _ hr,hp',one_mul,one_smul,add_sub_cancel]

include hd hv hw in
theorem scale_constant (χ : C.complexK →* ℂ) (hz : C.S z = z) (hy : C.S y = -y)
    (h₁ : C.B w v = 1) (h₂ : C.B y z = 1) (r : ℂˣ) :
    χ (scalePair hd hv hw h₁ r) = χ (scalePair hd hz hy h₂ r) := by
  obtain ⟨p,hp,hp'⟩ := send_pair hd hv hw hz hy h₁ h₂
  have he : p * scalePair hd hv hw h₁ r = scalePair hd hz hy h₂ r * p := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change p.val ((scalePair hd hv hw h₁ r).val x) =
      (scalePair hd hz hy h₂ r).val (p.val x)
    rw [scale_apply,scale_apply,map_add,map_add,map_smul,map_smul,← hp,← hp',
      isometry,isometry]
  apply mul_left_cancel₀ (char_nonzero χ p)
  rw [← map_mul,he,map_mul,mul_comm]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
