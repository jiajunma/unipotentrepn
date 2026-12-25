import CombUnipotent.Orbit.FlagDeterminant

/-! # A complex eigenline and its quaternionic partner -/

noncomputable section

namespace BMSZ.Orbit.JSquare
open Module LinearMap Hermitian
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : V →ₗ⋆[ℂ] V} {x : V}

theorem independent (hj : JSquare true J) (hx : x ≠ 0) (a : ℂ) : J x ≠ a • x := by
  intro h
  have hh := congrArg J h
  rw [hj,map_smulₛₗ,h,smul_smul,mul_comm,Complex.mul_conj] at hh
  have he : (-1 : ℂ) = ↑(Complex.normSq a) := smul_left_injective ℂ hx hh
  have hn := congrArg Complex.re he
  simp at hn
  linarith [Complex.normSq_nonneg a]

def line (J : V →ₗ⋆[ℂ] V) (x : V) : (ℂ × ℂ) →ₗ[ℂ] V :=
  ((LinearMap.id (R := ℂ)).smulRight x).coprod (LinearMap.id.smulRight (J x))

theorem line_apply (J : V →ₗ⋆[ℂ] V) (x : V) (p : ℂ × ℂ) :
    line J x p = p.1 • x + p.2 • J x := rfl

theorem line_injective (hj : JSquare true J) (hx : x ≠ 0) :
    Function.Injective (line J x) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ h
  change a • x + b • J x = 0 at h
  by_cases hb : b = 0
  · subst b; simp [hx] at h; rw [h]; rfl
  exfalso
  apply hj.independent hx (b⁻¹ * -a)
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ hb]

theorem line_stable (hj : JSquare true J) (x : V) : Stable J (range (line J x)) := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  refine ⟨(-conj b,conj a),?_⟩
  simp [line_apply,map_smulₛₗ,hj x,jsign,add_comm]

def diagonal (a : ℂ) := (mulLeft ℂ a).prodMap (mulLeft ℂ (conj a))

theorem diagonal_det (a : ℂ) : LinearMap.det (diagonal a) = Complex.normSq a := by
  rw [diagonal,det_prodMap,det_mulLeft,det_mulLeft,Complex.mul_conj]

theorem eigenpair {f : Module.End ℂ V} (hf : Intertwines J J f)
    {a : ℂ} (ha : f x = a • x) (p : ℂ × ℂ) :
    f (line J x p) = line J x (diagonal a p) := by
  rw [line_apply,map_add,map_smul,map_smul,← hf,ha,map_smulₛₗ,smul_smul,smul_smul]
  change _ = (a * p.1) • x + (conj a * p.2) • J x
  rw [mul_comm a,mul_comm (conj a)]

theorem eigenplane {f : Module.End ℂ V} (hj : JSquare true J) (hf : Intertwines J J f)
    {a : ℂ} (ha : f x = a • x) (hx : x ≠ 0) :
    ∃ A : Module.End ℂ (range (line J x)),
      (∀ v : range (line J x), f v = (A v).val) ∧ LinearMap.det A = Complex.normSq a := by
  let e := LinearEquiv.ofInjective _ (hj.line_injective hx)
  refine ⟨e.toLinearMap ∘ₗ diagonal a ∘ₗ e.symm.toLinearMap,?_,?_⟩
  · intro v
    obtain ⟨p,rfl⟩ := e.surjective v
    simp only [comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact eigenpair hf ha p
  · rw [det_conj,diagonal_det]

end BMSZ.Orbit.JSquare
