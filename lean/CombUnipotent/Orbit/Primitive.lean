import CombUnipotent.Orbit.DoubleLevel

/-!
# Primitive Hermitian forms of a real nilpotent

Index n denotes rows of length n+1. On ker X^(n+1) we keep the
degenerate form instead of choosing its nondegenerate quotient.
The two indices are maximal dimensions of definite subspaces.
-/

noncomputable section

namespace BMSZ.Orbit

open LinearMap Module ClassicalSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {X : Module.End ℂ V} {i j : ℕ}

/-- The normalization of (9.1) on the two extremal weight vectors of St_(n+1). -/
def primitiveFactor (d : ℂ) (n : ℕ) :=
  (-1 : ℂ)^(n/2) * phase (d * (-1)^n)

theorem primitiveFactor_two (d : ℂ) (n : ℕ) :
    primitiveFactor d (n+2) = -primitiveFactor d n := by
  rw [primitiveFactor,primitiveFactor,show (n+2)/2 = n/2+1 by omega,pow_succ,pow_add]
  norm_num

theorem primitiveFactor_conj (C : ClassicalSpace V) (n : ℕ) :
    conj (primitiveFactor C.d n) * (C.d * (-1)^n) = primitiveFactor C.d n := by
  have hh : (C.d * (-1)^n) * (C.d * (-1)^n) = 1 := by
    rw [mul_mul_mul_comm,C.d_sq,one_mul,← mul_pow,neg_mul_neg,one_mul,one_pow]
  rcases mul_self_eq_one_iff.mp hh with h|h <;> norm_num [primitiveFactor,h,phase]

/-- The primitive form before passing to the quotient. -/
def primitive (C : ClassicalSpace V) (X : Module.End ℂ V) (n : ℕ) (x y : V) :=
  primitiveFactor C.d n * C.B ((X^n) x) (C.J y)

theorem primitive_zero (C : ClassicalSpace V) (X : Module.End ℂ V) (x y : V) :
    primitive C X 0 x y = C.H x y := by simp [primitive,primitiveFactor,ClassicalSpace.H]

theorem primitive_hermitian (hx : X ∈ C.g) (hr : C.IsReal X) (n : ℕ) (x y : V) :
    conj (primitive C X n x y) = primitive C X n y x := by
  have he := comm_pow (X := X) (f := C.J) (fun v ↦ (hr v).symm) n x
  rw [primitive,primitive,map_mul,← C.B_J,C.J_sq,map_smul,smul_eq_mul,← he,
    C.B_swap y _,skew_pow hx n y]
  have hd : primitiveFactor C.d n * (-1)^n = conj (primitiveFactor C.d n) * C.d := by
    nth_rw 1 [← primitiveFactor_conj C n]
    rw [mul_assoc,mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  rw [← mul_assoc (primitiveFactor C.d n),hd]
  linear_combination conj (primitiveFactor C.d n) * C.d * C.B y ((X^n) (C.J x)) * C.ε_sq

theorem primitive_smul (C : ClassicalSpace V) (X : Module.End ℂ V) (n : ℕ) (c : ℂ) (x : V) :
    (primitive C X n (c • x) (c • x)).re =
      Complex.normSq c * (primitive C X n x x).re := by
  simp only [primitive,map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
  rw [show primitiveFactor C.d n * (conj c * (c * C.B ((X^n) x) (C.J x))) =
      c * conj c * (primitiveFactor C.d n * C.B ((X^n) x) (C.J x)) by ring,
    Complex.mul_conj,Complex.re_ofReal_mul]

/-- A definite subspace, parameterized by a complex frame. Positivity
on nonzero vectors forces injectivity. The sign is either 1 or -1. -/
def HasFrame (C : ClassicalSpace V) (X : Module.End ℂ V) (i : ℕ) (δ : ℝ) (r : ℕ) :=
  ∃ f : (Fin r → ℂ) →ₗ[ℂ] V, (∀ z, (X^(i+1)) (f z) = 0) ∧
    ∀ z, z ≠ 0 → 0 < δ * (primitive C X i (f z) (f z)).re

/-- The intrinsic signed row counts, with no bases fixed. -/
def Inertia (C : ClassicalSpace V) (X : Module.End ℂ V) (i : ℕ) (a : Signs) :=
  IsGreatest {r | HasFrame C X i 1 r} a.1 ∧ IsGreatest {r | HasFrame C X i (-1) r} a.2

def HasRows (C : ClassicalSpace V) (X : Module.End ℂ V) (E : SYD) :=
  ∀ i, Inertia C X i (SYD.value E i)

theorem frame_one {v : V} {δ : ℝ} (hk : (X^(i+1)) v = 0)
    (hp : 0 < δ * (primitive C X i v v).re) : HasFrame C X i δ 1 := by
  let f : (Fin 1 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  refine ⟨f.smulRight v,fun z ↦ by rw [smulRight_apply,map_smul,hk,smul_zero],?_⟩
  intro z hz
  have he : f z ≠ 0 := fun he ↦ hz (funext (Fin.forall_fin_one.mpr he))
  rw [smulRight_apply,primitive_smul,mul_left_comm]
  exact mul_pos (Complex.normSq_pos.mpr he) hp

theorem Inertia.mono {D : ClassicalSpace W} {Y : Module.End ℂ W} {a b : Signs}
    (ha : Inertia C X i a) (hb : Inertia D Y j b) (f : V →ₗ[ℂ] W)
    (h : ∀ x, (X^(i+1)) x = 0 → (Y^(j+1)) (f x) = 0 ∧
      primitive D Y j (f x) (f x) = primitive C X i x x) : a ≤ b := by
  have push {δ : ℝ} {r : ℕ} (hf : HasFrame C X i δ r) : HasFrame D Y j δ r := by
    obtain ⟨g,hg,hp⟩ := hf
    refine ⟨f.comp g,fun z ↦ (h _ (hg z)).1,fun z hz ↦ ?_⟩
    rw [comp_apply,(h _ (hg z)).2]
    exact hp z hz
  exact ⟨hb.1.2 (push ha.1.1),hb.2.2 (push ha.2.1)⟩

end BMSZ.Orbit
