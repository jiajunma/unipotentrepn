import CombUnipotent.Analysis.IntegralLeviSplit
import CombUnipotent.Analysis.IntegralPolarTwist

/-! # Algebraic characters vanish on unipotents -/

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
open BMSZ.Analysis.SectionTen.Moment Polynomial
variable {B : Subgroup (V ≃ₗ[ℂ] V)} {χ : B →* ℂ}
omit [FiniteDimensional ℂ V]

def AlgebraicOn (χ : B →* ℂ) := ∃ p : Poly V, ∀ g, χ g = ev g.val.toLinearMap p

theorem exponential (c : ℂ) (p : Polynomial ℂ) (h : ∀ m : ℕ, p.eval (m:ℂ) = c^m) :
    c = 1 := by
  have h₀ : p ≠ 0 := by
    intro hp
    have := h 0
    simp [hp] at this
  have e : p.comp (X + Polynomial.C 1) = Polynomial.C c * p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_comp,eval_add,eval_X,eval_C,eval_mul,
      ← Nat.cast_succ,h,pow_succ']
  have q := congrArg Polynomial.leadingCoeff e
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C];decide),(monic_X_add_C _).leadingCoeff,
    one_pow,mul_one,leadingCoeff_mul,leadingCoeff_C] at q
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr h₀) (q.symm.trans (one_mul _).symm)

def binom (n : ℕ) : Polynomial ℂ :=
  descPochhammer ℂ n * Polynomial.C (n.factorial:ℂ)⁻¹

theorem binom_eval (n m : ℕ) : (binom n).eval (m:ℂ) = (m.choose n:ℂ) := by
  rw [binom,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm,
    inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem unipotent_coordinate (N : Module.End ℂ V) (h : N^n = 0)
    (φ : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ p : Polynomial ℂ, ∀ m : ℕ, p.eval (m:ℂ) = φ ((N + 1)^m) := by
  refine ⟨∑ j ∈ Finset.range n, binom j * Polynomial.C (φ (N^j)),fun m ↦ ?_⟩
  rw [eval_finsetSum,(Commute.one_right N).add_pow,map_sum]
  apply Finset.sum_congr_of_eq_on_inter
  · intro j _ hj
    have hh : m < j := by simp only [Finset.mem_range] at hj;omega
    rw [eval_mul,binom_eval,Nat.choose_eq_zero_of_lt hh,Nat.cast_zero,zero_mul]
  · intro j _ hj
    have hh : n ≤ j := le_of_not_gt (by simpa only [Finset.mem_range] using hj)
    rw [pow_eq_zero_of_le hh h,zero_mul,zero_mul,map_zero]
  intro j _ _
  rw [eval_mul,binom_eval,eval_C,one_pow,mul_one,← nsmul_eq_mul',map_nsmul,nsmul_eq_mul]

theorem unipotent_value (N : Module.End ℂ V) (h : N^n = 0) (P : Poly V) :
    ∃ p : Polynomial ℂ, ∀ m : ℕ, p.eval (m:ℂ) = ev ((N + 1)^m) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,fun m ↦ by simp [ev]⟩
  | add p q ih ih' =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ih'
    exact ⟨f+g,fun m ↦ by rw [eval_add,hf,hg,map_add]⟩
  | mul_X p a ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := unipotent_coordinate N h a
    exact ⟨f*g,fun m ↦ by rw [eval_mul,hf,hg,map_mul,ev,MvPolynomial.eval_X]⟩

theorem AlgebraicOn.trivial (h : AlgebraicOn χ) {g : B} (hn : IsNilpotent (g.val.toLinearMap - 1)) :
    χ g = 1 := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨n,hn⟩ := hn
  obtain ⟨p,hp⟩ := unipotent_value _ hn P
  apply exponential (χ g) p
  intro m
  rw [hp,sub_add_cancel,← map_pow,hP]
  have he : (g^m).val.toLinearMap = g.val.toLinearMap^m :=
    LinearMap.ext fun v ↦ by
      change (g.val^m) v = _
      rw [pow_apply_eq_iterate,pow_apply_eq_iterate];rfl
  rw [he]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
