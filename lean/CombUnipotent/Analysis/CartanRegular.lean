import CombUnipotent.Analysis.CartanConjugacyFormula

/-!
# Orthogonal directions adapted to a real or quaternionic structure
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular

open RootDensity ClassicalSpace Module Conjugacy
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

theorem unit_multiple {x : V} (hx : x ≠ 0) :
    ∃ r : ℝ, C.h ((r : ℂ) • x) ((r : ℂ) • x) = 1 := by
  have hp := C.h_pos hx
  have he : C.h x x = ((C.h x x).re : ℂ) := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im (C.h_conj x x)
      simp only [Complex.conj_im] at h
      rw [Complex.ofReal_im]
      linarith
  let r := Real.sqrt (C.h x x).re
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hh : C.h x x = (r : ℂ) * r := by
    rw [← Complex.ofReal_mul,show r * r = _ from Real.mul_self_sqrt hp.le]
    exact he
  refine ⟨r⁻¹,?_⟩
  rw [hsmul,hsmul',Complex.conj_ofReal,hh,Complex.ofReal_inv,inv_mul_cancel_left₀ hr,
    inv_mul_cancel₀ hr]

theorem skew_J (h : C.ε * C.d = -1) (x : V) : C.h x (C.J x) = 0 := by
  have he := hJ C x (C.J x)
  rw [C.J_sq,h,neg_one_smul,C.h_conj] at he
  have h' : C.h (C.J x) x = 0 := by
    simp only [ClassicalSpace.h,map_neg] at he
    exact neg_eq_self.mp he
  rw [← C.h_conj,h',map_zero]

theorem flip_zero {x y : V} (h : C.h x y = 0) : C.h y x = 0 := by
  rw [← C.h_conj,h,map_zero]

theorem J_zero {x y : V} (h : C.h x (C.J y) = 0) : C.h (C.J x) y = 0 := by
  have he := hJ C x (C.J y)
  rw [C.J_sq,hsmul',h,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by
    rcases C.ε_cases with h'|h' <;> rcases C.d_cases with h''|h'' <;> simp [h',h''])

theorem J_zero' {x y : V} (h : C.h x y = 0) : C.h (C.J x) (C.J y) = 0 := by
  rw [hJ,h,map_zero]

theorem real_vector {W : Submodule ℂ V} (hw : ∀ v ∈ W, C.J v ∈ W)
    (h : C.ε * C.d = 1) (hne : W ≠ ⊥) : ∃ x ∈ W, x ≠ 0 ∧ C.J x = x := by
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases he : v + C.J v = 0
  · refine ⟨Complex.I • v,W.smul_mem _ hv,smul_ne_zero Complex.I_ne_zero hv',?_⟩
    rw [map_smulₛₗ,Complex.conj_I,eq_neg_of_add_eq_zero_right he,neg_smul,smul_neg,neg_neg]
  · exact ⟨v + C.J v,W.add_mem hv (hw v hv),he,by rw [map_add,C.J_sq,h,one_smul,add_comm]⟩

theorem orthogonal_choice {ι : Type*} [Fintype ι] (W : Submodule ℂ V) (v : ι → V)
    (h : Fintype.card ι < finrank ℂ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i, C.h x (v i) = 0 := by
  let T : W →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x i ↦ C.h x (v i)
      map_add' := fun x y ↦ by ext i; simp [ClassicalSpace.h]
      map_smul' := fun r x ↦ by ext i; simp [hsmul] }
  have hn : LinearMap.ker T ≠ ⊥ := by
    intro he
    have h' := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    exact (not_le.mpr h) (by simpa using h')
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨x,x.property,fun hc ↦ hx' (Subtype.ext hc),fun i ↦ congrFun (LinearMap.mem_ker.mp hx) i⟩

end BMSZ.Analysis.Polar.Regular
