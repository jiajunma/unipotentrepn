import CombUnipotent.Analysis.CartanConjugacyMatching

/-!
# Equivariant rank corrections

Averaging over the two symmetries can annihilate a rank-one map.
The two phases y and i y recover the complex-linear contribution.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Conjugacy

open RootDensity ClassicalSpace Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

def line (x y : V) : End ℂ V where
  toFun v := C.h v x • y
  map_add' v w := by simp [ClassicalSpace.h,add_smul]
  map_smul' c v := by simp [hsmul,smul_smul]

def both (x y : V) : End ℂ V := line C x y + line C (C.L x) (C.L y)

def average (x y : V) : End ℂ V := both C x y + both C (C.J x) (C.J y)

theorem line_apply (x y v : V) : line C x y v = C.h v x • y := rfl

theorem both_apply (x y v : V) :
    both C x y v = C.h v x • y + C.h v (C.L x) • C.L y := rfl

theorem average_apply (x y v : V) :
    average C x y v = both C x y v + both C (C.J x) (C.J y) v := rfl

theorem line_neg (x y : V) : line C (-x) (-y) = line C x y := by
  ext v
  simp [line_apply,ClassicalSpace.h]

theorem both_L (x y : V) : both C (C.L x) (C.L y) = both C x y := by
  rw [both,C.L_sq,C.L_sq,add_comm]
  rcases C.d_cases with h|h <;> simp [h,line_neg,both]

theorem both_J (x y : V) : both C (C.J (C.J x)) (C.J (C.J y)) = both C x y := by
  rw [C.J_sq,C.J_sq]
  rcases C.d_cases with h|h <;> rcases C.ε_cases with k|k <;> simp [h,k,line_neg,both]

theorem both_comm (x y v : V) : both C x y (C.L v) = C.L (both C x y v) := by
  conv_lhs => rw [← both_L C x y]
  rw [both_apply,both_apply,hL,hL,map_add,map_smul,map_smul]

theorem both_real (x y v : V) : C.J (both C x y v) = both C (C.J x) (C.J y) (C.J v) := by
  rw [both_apply,both_apply,map_add,map_smulₛₗ,map_smulₛₗ,← C.comm,← C.comm,hJ,hJ]

theorem average_L (x y v : V) : average C x y (C.L v) = C.L (average C x y v) := by
  rw [average_apply,average_apply,both_comm,both_comm,map_add]

theorem average_J (x y v : V) : average C x y (C.J v) = C.J (average C x y v) := by
  rw [average_apply,average_apply,map_add,both_real,both_real,both_J,add_comm]

theorem both_smul (x y v : V) (r : ℂ) : both C x (r • y) v = r • both C x y v := by
  rw [both_apply,both_apply,map_smul,smul_add,smul_comm (C.h v x) r,smul_comm (C.h v (C.L x)) r]

theorem average_ne (x y : V) (h : both C x y x ≠ 0) :
    average C x y x ≠ 0 ∨ average C x (Complex.I • y) x ≠ 0 := by
  by_contra! hc
  obtain ⟨h₁,h₂⟩ := hc
  rw [average_apply] at h₁
  rw [average_apply,map_smulₛₗ,Complex.conj_I,both_smul,both_smul,neg_smul,← sub_eq_add_neg,
    ← smul_sub] at h₂
  have he := (smul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero
  rw [← sub_eq_zero.mp he,← two_smul ℂ] at h₁
  exact h ((smul_eq_zero.mp h₁).resolve_left (by norm_num))

theorem both_nonzero {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : C.h x (C.L x) = 0 ∨ ∃ c : ℂ, C.S x = c • x ∧ C.S y = c • y) :
    both C x y x ≠ 0 := by
  rw [both_apply]
  rcases h with h | ⟨c,hx',hy'⟩
  · rw [h,zero_smul,add_zero]
    exact smul_ne_zero (hnz C hx) hy
  · have he : C.h x (C.L x) • C.L y = C.h x x • y := by
      have hh := hL C x x
      rw [C.L_eq_phase_S,C.L_eq_phase_S,hx',hy',smul_smul,smul_smul]
      rw [C.L_eq_phase_S,hx',smul_smul,hsmul] at hh
      simp only [smul_smul]
      refine Eq.trans ?_ (congrArg (· • y) hh)
      congr 1
      ring
    rw [he,← two_smul ℂ]
    exact smul_ne_zero (by norm_num) (smul_ne_zero (hnz C hx) hy)

variable {a b : C.realGroup} {r : ℝ} {x y : V}

theorem line_inter (ha : Symmetric C a.val.toLinearMap)
    (hx : a.val x = (r : ℂ) • x) (hy : b.val y = (r : ℂ) • y) (v : V) :
    line C x y (a.val v) = b.val (line C x y v) := by
  have he : C.h (a.val v) x = C.h v (a.val x) := ha _ _
  rw [line_apply,he,hx,hsmul',Complex.conj_ofReal,line_apply,map_smul,hy,smul_comm,smul_smul]

theorem both_inter (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹)
    (hr : 0 < r) (hx : a.val x = (r : ℂ) • x) (hy : b.val y = (r : ℂ) • y) (v : V) :
    both C x y (a.val v) = b.val (both C x y v) := by
  have hs := selfadjoint C ha
  simp only [both,LinearMap.add_apply,map_add]
  rw [line_inter C hs hx hy,line_inter C hs (inverse_eigen C ha hr hx) (inverse_eigen C hb hr hy)]

theorem average_inter (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹)
    (hr : 0 < r) (hx : a.val x = (r : ℂ) • x) (hy : b.val y = (r : ℂ) • y) (v : V) :
    average C x y (a.val v) = b.val (average C x y v) := by
  rw [average_apply,average_apply,map_add,both_inter C ha hb hr hx hy,
    both_inter C ha hb hr]
  · rw [← a.property.2,hx,map_smulₛₗ,Complex.conj_ofReal]
  · rw [← b.property.2,hy,map_smulₛₗ,Complex.conj_ofReal]

end BMSZ.Analysis.Polar.Conjugacy
