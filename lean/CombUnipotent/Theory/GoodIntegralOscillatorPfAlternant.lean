import CombUnipotent.Theory.GoodIntegralOscillatorPfProduct

/-! # The alternating sum of ordered pair monomials -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

def factor (v : Point α → ι) (i : α) : Entries ι :=
  X (v (i,false),v (i,true))

def term (v : Point α → ι) : Entries ι := ∏ i, factor v i

def eps [DecidableEq α] (σ : Perm α) : ℂ := ((Perm.sign σ : ℤˣ) : ℤ)

def raw (v : Point α → ι) : Entries ι :=
  ∑ σ : Perm (Point α), C (eps σ) * term (v ∘ σ)

omit [Fintype ι] in
theorem cancel [DecidableEq α] (f : Perm α → Poly ι) (π : Perm (Perm α))
    (hs : ∀ σ, eps (π σ) = -eps σ) (hf : ∀ σ, f (π σ) = f σ) :
    ∑ σ : Perm α, C (eps σ) * f σ = 0 := by
  let p : Poly ι := ∑ σ : Perm α, C (eps σ) * f σ
  have he : -p = p := by
    have h := Equiv.sum_comp π (fun σ ↦ C (eps σ) * f σ)
    simp only [hs,hf,map_neg,neg_mul,Finset.sum_neg_distrib] at h
    exact h
  have h : (2:ℂ) • p = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact he
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

omit [Fintype ι] in
theorem duplicate {v : Point α → ι} {a b : Point α} (h : a ≠ b) (e : v a = v b) :
    raw v = 0 := by
  unfold raw
  apply cancel (fun σ ↦ term (v ∘ σ)) (Equiv.mulLeft (swap a b))
  · intro σ
    change eps (swap a b * σ) = _
    simp [eps,map_mul,sign_swap h]
  intro σ
  have hs : v ∘ swap a b = v := by
    funext t
    simp only [Function.comp_apply]
    by_cases ht : t = a
    · rw [ht,swap_apply_left,e]
    by_cases hu : t = b
    · rw [hu,swap_apply_right,e]
    rw [swap_apply_of_ne_of_ne ht hu]
  change term ((v ∘ swap a b) ∘ σ) = _
  rw [hs]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
