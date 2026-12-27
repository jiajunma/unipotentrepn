import CombUnipotent.Analysis.PrincipalWittShellCompact

/-! # Principal singular vectors without a choice of orthonormal coordinates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Datum
open Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Datum X)

theorem expand (x y : X) (t : ℝ) :
    A.dot (y + t • x) (y + t • x) =
      A.dot y y + 2 * t * A.dot x y + t^2 * A.dot x x := by
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [A.symm y x]
  ring

theorem lower (g : A.G) (x : X) :
    2 * A.dot x x ≤ A.dot (g x) (g x) + A.dot (g (A.J x)) (g (A.J x)) := by
  have h := A.nonneg (g x + A.J (g (A.J x)))
  rw [map_add A.dot,LinearMap.add_apply,map_add,map_add,A.symm (A.J (g (A.J x))) (g x),
    A.iso,A.skew,A.sq,map_neg] at h
  linarith

theorem compact_of_le (g : A.G) (h : ∀ x, A.dot (g x) (g x) ≤ A.dot x x) : g ∈ A.K := by
  have he (x : X) : A.dot (g x) (g x) = A.dot x x := by
    have hj := h (A.J x)
    rw [A.iso] at hj
    linarith [h x,A.lower g x]
  rw [A.mem_K]
  intro x y
  have hh := he (x + y)
  rw [A.add_apply,map_add A.dot,map_add A.dot,LinearMap.add_apply,LinearMap.add_apply] at hh
  simp only [map_add,A.symm y x,A.symm (g y) (g x),he] at hh
  linarith

private theorem slope {C D : ℝ} (h : ∀ t : ℝ, 2*t*D ≤ C) : D = 0 := by
  by_contra hn
  have he : 2*((C+1)/(2*D))*D = C+1 := by field_simp
  linarith [h ((C+1)/(2*D))]

theorem eigen (g : A.G) (x : X) (c : ℝ) (h : ∀ y, A.dot (g y) (g y) ≤ c * A.dot y y)
    (he : A.dot (g x) (g x) = c * A.dot x x) (y : X) :
    A.dot (g x) (g y) = c * A.dot x y := by
  apply sub_eq_zero.mp
  refine slope (C := c * A.dot y y - A.dot (g y) (g y)) ?_
  intro t
  have ht := h (y + t • x)
  rw [A.add_apply,A.smul_apply,A.expand,A.expand,he] at ht
  linarith

variable [Nontrivial X] [FiniteDimensional ℝ X]

theorem principal (g : A.G) :
    ∃ x, A.dot x x = 1 ∧ ∀ y, A.dot (g y) (g y) ≤ A.dot (g x) (g x) * A.dot y y := by
  have h : Continuous (fun y ↦ A.dot (g y) (g y)) := A.energy_cont.comp g.val.1.continuous
  obtain ⟨x,hx,hm⟩ := A.unit_compact.exists_isMaxOn A.unit_nonempty h.continuousOn
  refine ⟨x,hx,fun y ↦ ?_⟩
  by_cases hy : y = 0
  · simp [hy,A.zero_apply]
  have he : A.dot (g ((√(A.dot y y))⁻¹ • y)) (g ((√(A.dot y y))⁻¹ • y)) ≤
      A.dot (g x) (g x) := hm (A.normalize hy)
  rwa [A.smul_apply,A.dot_smul,inv_pow,sq_sqrt (A.pos y hy).le,← div_eq_inv_mul,
    div_le_iff₀ (A.pos y hy)] at he

theorem singular (g : A.G) :
    ∃ (x : X) (r : ℝ), 0 ≤ r ∧ A.dot x x = 1 ∧
      (∀ y, A.dot (g x) (g y) = (exp r)^2 * A.dot x y) ∧
      (r = 0 → g ∈ A.K) ∧ (∀ y, A.dot (g y) (g y) ≤ (exp r)^2 * A.dot y y) := by
  obtain ⟨x,hx,h⟩ := A.principal g
  have h₁ : 1 ≤ A.dot (g x) (g x) := by
    have hh := h (A.J x)
    rw [A.iso,hx,mul_one] at hh
    have hl := A.lower g x
    rw [hx] at hl
    linarith
  let r := log (A.dot (g x) (g x))/2
  have he : (exp r)^2 = A.dot (g x) (g x) := by
    rw [pow_two,← exp_add,show r+r=log (A.dot (g x) (g x)) from add_halves _,
      exp_log (zero_lt_one.trans_le h₁)]
  refine ⟨x,r,div_nonneg (log_nonneg h₁) (by norm_num),hx,?_,?_,?_⟩
  · rw [he]
    exact A.eigen g x _ h (by rw [hx,mul_one])
  · intro hr
    apply A.compact_of_le
    simpa only [← he,hr,exp_zero,one_pow,one_mul] using h
  · rw [he]
    exact h

end BMSZ.Analysis.Principal.Model.Witt.Datum
