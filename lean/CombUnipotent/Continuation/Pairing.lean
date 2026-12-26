import CombUnipotent.JInduction.Central

/-! # Separating invariant pairings for the tau operators -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Fintype G] (ρ : Representation ℂ G V)

/-- A family of real invariant pairings, indexed by complex linear forms.
It works even when no inner product on the module has been fixed. -/
def pair (f : V →ₗ[ℂ] ℂ) (x y : V) : ℝ :=
  ∑ g, (f (ρ g x)).re * (f (ρ g y)).re

theorem separate {x : V} (h : ∀ f, pair ρ f x x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  have he := (sum_eq_zero_iff_of_nonneg (fun (g : G) _ ↦ mul_self_nonneg (f (ρ g x)).re)).mp
    (h f) 1 (mem_univ _)
  simp [hf] at he

theorem pair_subst (f : V →ₗ[ℂ] ℂ) (x y : V) (k : G) :
    pair ρ f (ρ k x) y = pair ρ f x (ρ k⁻¹ y) := by
  refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g ↦ ?_
  rw [show (Equiv.mulRight k) g = g*k from rfl, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel_right]

theorem signed_subst (χ : G →* ℂ) (hq : ∀ g, χ g * χ g = 1)
    (f : V →ₗ[ℂ] ℂ) (x y : V) (k : G) :
    pair ρ f (twist χ ρ k x) y = pair ρ f x (twist χ ρ k⁻¹ y) := by
  have hi : χ k⁻¹ = χ k := by
    rw [← one_mul (χ k⁻¹), ← hq k, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  change pair ρ f (χ k • ρ k x) y = pair ρ f x (χ k⁻¹ • ρ k⁻¹ y)
  rw [hi]
  rcases mul_self_eq_one_iff.mp (hq k) with h|h
  · rw [h,one_smul,one_smul,pair_subst]
  · rw [h,neg_one_smul,neg_one_smul]
    simpa [pair] using congrArg Neg.neg (pair_subst ρ f x y k)

theorem pair_sum {I : Type} [Fintype I] (f : V →ₗ[ℂ] ℂ) (x : I → V) (y : V) :
    pair ρ f (∑ i, x i) y = ∑ i, pair ρ f (x i) y := by
  simp only [pair,map_sum,Complex.re_sum,sum_mul]
  rw [sum_comm]

theorem sum_pair {I : Type} [Fintype I] (f : V →ₗ[ℂ] ℂ) (x : V) (y : I → V) :
    pair ρ f x (∑ i, y i) = ∑ i, pair ρ f x (y i) := by
  simp only [pair,map_sum,Complex.re_sum,mul_sum]
  rw [sum_comm]

def Symmetric (A : Module.End ℂ V) : Prop :=
  ∀ f x y, pair ρ f (A x) y = pair ρ f x (A y)

theorem reverse_zero {A B : Module.End ℂ V} (ha : Symmetric ρ A)
    (hb : Symmetric ρ B) (h : A * B = 0) : B * A = 0 := by
  ext x
  change B (A x) = 0
  refine separate ρ fun f ↦ ?_
  rw [hb, ha, ← mul_apply_eq_comp A, h]
  simp [pair]

theorem reverse_ne {A B : Module.End ℂ V} (ha : Symmetric ρ A) (hb : Symmetric ρ B) :
    A * B ≠ 0 ↔ B * A ≠ 0 :=
  not_congr ⟨reverse_zero ρ ha hb,reverse_zero ρ hb ha⟩

end BMSZ.Counting.Continuation
