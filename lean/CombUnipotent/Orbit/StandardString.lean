import CombUnipotent.Orbit.PrimitiveType

/-!
# Comparison with the normalization of St_(n+1) in (9.1) and (9.6)

The data below are the coordinate identities of the real sl₂
decomposition on the monomials e₁^(n-i)e₂^i. No comparison of
signatures or dimensions of kernels is part of these data.
-/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {C : ClassicalSpace V} {D : ClassicalSpace M} {X : Module.End ℂ V} {n : ℕ}

def high (n : ℕ) : Fin (n+1) → ℂ := Pi.single 0 1
def low (n : ℕ) : Fin (n+1) → ℂ := Pi.single (Fin.last n) 1

/-- The components of a multiplicity space tensored with St_(n+1).
Only the two endpoint values of the invariant pairing and the actions
on the lowest vector are needed. -/
structure StandardString (C : ClassicalSpace V) (X : Module.End ℂ V) (D : ClassicalSpace M)
    (n : ℕ) where
  st : ClassicalSpace (Fin (n+1) → ℂ)
  f : Fin (n+1) → M →ₗ[ℂ] V
  bottom_real : st.J (low n) = low n
  bottom_cartan : st.L (low n) = (-1 : ℂ)^(n/2) • high n
  top_zero : ∀ v, X (f 0 v) = 0
  raise : ∀ (i : Fin n) v, X (f i.succ v) = (i.val+1 : ℂ) • f i.castSucc v
  dot : C.d = D.d * (-1)^n
  real : ∀ v, C.J (f (Fin.last n) v) = f (Fin.last n) (D.J v)
  pairing : ∀ v w, C.B (f 0 v) (f (Fin.last n) w) = D.B v w * st.B (high n) (low n)

theorem zero_real (D : ClassicalSpace M) : RealElement D 0 :=
  ⟨Submodule.zero_mem _,fun _ ↦ map_zero _⟩

namespace StandardString
variable (A : StandardString C X D n)

theorem endpoint (j : ℕ) (hj : j ≤ n) (v : M) :
    (X^j) (A.f ⟨j,by omega⟩ v) = (j.factorial : ℂ) • A.f 0 v := by
  induction j with
  | zero => simp
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    rw [pow_succ,Module.End.mul_eq_comp,comp_apply]
    change (X^j) (X (A.f i.succ v)) = _
    rw [A.raise,map_smul]
    change (j+1 : ℂ) • ((X^j) (A.f ⟨j,by omega⟩ v)) = _
    rw [ih (by omega),smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem last (v : M) : (X^n) (A.f (Fin.last n) v) = (n.factorial : ℂ) • A.f 0 v :=
  A.endpoint n (le_refl n) v

theorem killed (v : M) : (X^(n+1)) (A.f (Fin.last n) v) = 0 := by
  rw [pow_succ',Module.End.mul_eq_comp,comp_apply,A.last,map_smul,A.top_zero,
    smul_zero]

def scale (A : StandardString C X D n) :=
  (n.factorial : ℝ) * (A.st.h (low n) (low n)).re

theorem scale_pos : 0 < A.scale := by
  have hn : low n ≠ 0 := by
    intro he
    have hz := congrFun he (Fin.last n)
    simp [low] at hz
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n) (A.st.h_pos hn)

theorem normalization (x y : M) :
    primitive C X n (A.f (Fin.last n) x) (A.f (Fin.last n) y) =
      (A.scale : ℂ) * D.H x y := by
  have he : C.d * (-1)^n = D.d := by
    rw [A.dot,mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  have hh : ((A.st.h (low n) (low n)).re : ℂ) = A.st.h (low n) (low n) :=
    Complex.conj_eq_iff_re.mp (A.st.h_conj _ _)
  rw [primitive,primitiveFactor,he,A.last,A.real,map_smul,
    LinearMap.smul_apply,smul_eq_mul,A.pairing,scale,Complex.ofReal_mul,Complex.ofReal_natCast,hh,
    ClassicalSpace.h,A.bottom_cartan,A.bottom_real,map_smul,LinearMap.smul_apply,smul_eq_mul,
    ClassicalSpace.H]
  ring

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ M]

include A
theorem bound (h : RealElement C X) (δ : ℝ) :
    ((zero_real D).form 0).index δ ⊤ ≤ (h.form n).index δ (ker (X^(n+1))) := by
  obtain ⟨g,_,hg⟩ := (((zero_real D).form 0).frame_spec δ ⊤).1
  refine ((h.form n).frame_spec _ _).2
    ⟨(A.f (Fin.last n)).comp g,fun z ↦ A.killed (g z),?_⟩
  intro z hz
  have hh := hg z hz
  rw [Hermitian.val,RealElement.form_apply,primitive_zero] at hh
  rw [Hermitian.val,comp_apply,RealElement.form_apply,A.normalization,Complex.re_ofReal_mul,
    mul_left_comm]
  exact mul_pos A.scale_pos hh

theorem dominates (h : RealElement C X) : D.gradingSignature ≤ h.pair n := by
  rw [← (zero_real D).total_zero]
  exact ⟨A.bound h 1,A.bound h (-1)⟩

end StandardString
end BMSZ.Orbit
