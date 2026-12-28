import CombUnipotent.Theory.SiegelCircleFixed

/-! # A polarization identity for words of commuting operators -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle
open Polynomial

variable {X₀ : Type*} [AddCommGroup X₀] [Module ℂ X₀]

theorem circle (p q : ℂ[X])
    (h : ∀ z : ℂ, conj z * z = 1 → p.eval z = q.eval z) : p = q := by
  let := (Set.Ioc_infinite (show -Real.pi < Real.pi by linarith [Real.pi_pos])).to_subtype
  let : Infinite Circle := Infinite.of_injective _ Circle.argEquiv.symm.injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (f := fun z : Circle ↦ (z : ℂ))
    Subtype.val_injective).mono ?_
  rintro _ ⟨z,rfl⟩
  exact h _ (by rw [Complex.conj_mul',Circle.norm_coe]; simp)

theorem power (A B : End ℂ X₀) (L : X₀ →ₗ[ℂ] ℂ) (n : ℕ) (v : X₀) :
    ∃ p : ℂ[X], ∀ z : ℂ, p.eval z = L (((A + z • B) ^ n) v) := by
  induction n generalizing v with
  | zero => exact ⟨C (L v), by simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (A v)
    obtain ⟨q,hq⟩ := ih (B v)
    exact ⟨p + X*q,fun z ↦ by
      simp only [eval_add,eval_mul,eval_X,hp,hq,pow_succ,mul_apply_eq_comp,
        LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]⟩

theorem first {A B : End ℂ X₀} (h : Commute B A)
    (L : X₀ →ₗ[ℂ] ℂ) (n : ℕ) (v : X₀) (p : ℂ[X])
    (hp : ∀ z : ℂ, p.eval z = L (((A + z • B) ^ (n+1)) v)) :
    p.coeff 1 = (n+1 : ℂ) * L ((A^n) (B v)) := by
  induction n generalizing v p with
  | zero =>
    have he : p = C (L (A v)) + X * C (L (B v)) := by
      apply Polynomial.funext
      intro z
      simp [hp]
      exact mul_comm _ _
    rw [he,coeff_add,coeff_X_mul _ 0]
    simp
  | succ n ih =>
    obtain ⟨a,ha⟩ := power A B L (n+1) (A v)
    obtain ⟨b,hb⟩ := power A B L (n+1) (B v)
    have he : p = a + X*b := by
      apply Polynomial.funext
      intro z
      rw [hp,eval_add,eval_mul,eval_X,ha,hb,pow_succ _ (n+1)]
      simp [mul_apply_eq_comp]
    have hv : B (A v) = A (B v) := LinearMap.congr_fun h.eq v
    rw [he,coeff_add,coeff_X_mul _ 0,coeff_zero_eq_eval_zero,hb,ih _ _ ha,hv,
      zero_smul,add_zero,pow_succ,mul_apply_eq_comp,Nat.cast_succ]
    ring

theorem extract {A B : End ℂ X₀} (h : Commute B A) (L : X₀ →ₗ[ℂ] ℂ)
    (n : ℕ) (v : X₀) (hp : ∀ z : ℂ, L (((A + z • B)^(n+1)) v) = 0) :
    L ((A^n) (B v)) = 0 := by
  have he := first h L n v 0 (fun z ↦ by rw [hp,eval_zero])
  rw [coeff_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem opposite {A B : End ℂ X₀} (L : X₀ →ₗ[ℂ] ℂ) (n : ℕ) (v : X₀) {d : ℕ}
    (hd : 0 < d) {c : ℂ}
    (h : ∀ z : ℂ, conj z * z = 1 → z^d * L (((A + z • B)^n) v) = c) : c = 0 := by
  obtain ⟨p,hp⟩ := power A B L n v
  have he : X^d * p = C c := by
    apply circle
    intro z hz
    rw [eval_mul,eval_pow,eval_X,hp,h z hz,eval_C]
  have h0 := congrArg (Polynomial.eval (0:ℂ)) he
  simpa [zero_pow hd.ne'] using h0.symm

end BMSZ.Theory.SiegelPowers
