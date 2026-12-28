import CombUnipotent.Theory.GoodIntegralOscillatorSkewField

/-! # Leading coefficients when only selected variables count -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

variable (D : ι → Prop)

def score (m : ι →₀ ℕ) := ∑ x, if D x then m x else 0

theorem score_add (m n : ι →₀ ℕ) : score D (m+n) = score D m + score D n := by
  rw [score,score,score,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_apply]
  split <;> simp

theorem score_single (i : ι) :
    score D (Finsupp.single i 1) = if D i then 1 else 0 := by
  rw [score,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ ?_)]
  · rw [Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hj,ite_self]

def Lead (p : Poly ι) (m : ι →₀ ℕ) : Prop :=
  p.coeff m ≠ 0 ∧ ∀ n, p.coeff n ≠ 0 → score D n ≤ score D m

theorem lead {p : Poly ι} (hp : p ≠ 0) : ∃ m, Lead D p m := by
  obtain ⟨m,hm,h⟩ := p.support.exists_max_image (score D)
    (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hp))
  exact ⟨m,mem_support_iff.mp hm,fun n hn ↦ h _ (mem_support_iff.mpr hn)⟩

omit [Fintype ι] in
theorem detected (p : Poly ι) (d : ι →₀ ℕ) (i : ι) :
    (pderiv i p).coeff d ≠ 0 ↔ p.coeff (d + Finsupp.single i 1) ≠ 0 := by
  rw [coeff_pderiv,mul_ne_zero_iff]
  exact and_iff_left (by exact_mod_cast Nat.succ_ne_zero (d i))

omit [Fintype ι] in
theorem cut {m : ι →₀ ℕ} {i : ι} (h : m i ≠ 0) :
    ∃ d, m = d + Finsupp.single i 1 :=
  ⟨_,(tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))).symm⟩

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
