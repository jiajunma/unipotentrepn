import CombUnipotent.Annihilator.Powers
import CombUnipotent.Annihilator.Growth

/-! # Polarization along an additive group of directions -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Powers
open Module Polynomial
open scoped Classical

variable {A : Type} [CommRing A] [Algebra ℂ A] (t : Dual ℂ A)

theorem one_factor (x y : A) (k : ℕ)
    (h : ∀ n : ℕ, t ((x + n • y)^(k+1)) = 0) : t (y * x^k) = 0 := by
  let d := k+1
  let z (i : ℕ) := y^i * x^(d-i) * (d.choose i : A)
  let p := ∑ i ∈ Finset.range (d+1), C (t (z i)) * X^i
  have hp (a : ℂ) : p.eval a = t ((x + a • y)^d) := by
    unfold p
    rw [add_comm x,add_pow,eval_finsetSum,map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul,eval_C,eval_pow,eval_X,smul_pow,smul_mul_assoc,smul_mul_assoc,map_smul,
      smul_eq_mul,mul_comm]
  have he : p = 0 := by
    apply p.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change p.eval (n : ℂ) = eval (n : ℂ) 0
    rw [hp,Nat.cast_smul_eq_nsmul,eval_zero]
    exact h n
  have h1 : t (z 1) = 0 := by
    have hc := congrArg (fun q : ℂ[X] ↦ q.coeff 1) he
    simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,d] using hc
  have hz : z 1 = (k+1) • (y * x^k) := by
    simp [z,d,nsmul_eq_mul,mul_comm]
  rw [hz,map_nsmul,nsmul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)

variable {G : Type} [AddCommGroup G] (f : G →+ A)

/-- Expand one letter at a time. Only sums of directions with integral
coefficients are needed in order to recover all mixed products. -/
theorem mixed_powers {d : ℕ} (h : ∀ x, t (f x ^ d) = 0)
    (l : List G) (k : ℕ) (hl : l.length + k = d) (x : G) :
    t (word f l * f x ^ k) = 0 := by
  induction l generalizing k x with
  | nil =>
    have he : k = d := by simpa using hl
    simpa [word,he] using h x
  | cons y l ih =>
    let u := t.comp (LinearMap.mul ℂ A (word f l))
    have hv : u (f y * f x ^ k) = 0 := by
      apply one_factor
      intro n
      change t (word f l * (f x + n • f y) ^ (k+1)) = 0
      rw [← map_nsmul,← map_add]
      exact ih (k+1) (by rw [List.length_cons] at hl; omega) (x + n • y)
    change t (word f l * (f y * f x ^ k)) = 0 at hv
    rw [word_cons,mul_comm (f y),mul_assoc]
    exact hv

theorem word_of_powers {d : ℕ} (h : ∀ x, t (f x ^ d) = 0)
    (l : List G) (hl : l.length = d) : t (word f l) = 0 := by
  simpa using mixed_powers t f h l 0 (by simpa using hl) 0

end BMSZ.Counting.Continuation.AV.Powers
