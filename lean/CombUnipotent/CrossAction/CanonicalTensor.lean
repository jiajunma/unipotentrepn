import CombUnipotent.CrossAction.CanonicalLaurent

/-! # The tensor product of normalized canonical columns -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

variable {A B : Type}

theorem Negative.add {x y : Ring} (hx : Negative x) (hy : Negative y) : Negative (x+y) := by
  intro n hn
  simp [hx n hn,hy n hn]

theorem Negative.mul {x y : Ring} (hx : Negative x) (hy : Negative y) : Negative (x*y) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  refine Finset.sum_eq_zero (fun i hi ↦ ?_)
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero (fun j hj ↦ ?_)
  have ha : i < 0 := lt_of_not_ge fun h ↦ Finsupp.mem_support_iff.mp hi (hx i h)
  have hb : j < 0 := lt_of_not_ge fun h ↦ Finsupp.mem_support_iff.mp hj (hy j h)
  exact ite_eq_right (by omega)

def pair (x : A → Ring) (y : B → Ring) (j : A × B) : Ring := x j.1 * y j.2

namespace Table
variable (b : Table A) (g : Table B)

def tensor : Table (A × B) where
  rank i := b.rank i.1 + g.rank i.2
  B i := pair (b.B i.1) (g.B i.2)
  diag i := by simp [pair,b.diag,g.diag]
  lower := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he hn
    change b.B i k * g.B j l = 0
    change b.rank i + g.rank j ≤ b.rank k + g.rank l at he
    by_cases e : i = k
    · subst k
      rw [g.lower j l (by omega) (fun h ↦ hn (Prod.ext rfl h)),mul_zero]
    by_cases f : b.rank i ≤ b.rank k
    · rw [b.lower i k f e,zero_mul]
    have h : g.rank j < g.rank l := by omega
    rw [g.lower j l h.le (fun e ↦ h.ne (congrArg _ e)),mul_zero]

variable [Fintype A] [Fintype B]

theorem bar_pair (x : A → Ring) (y : B → Ring) :
    (b.tensor g).bar (pair x y) = pair (b.bar x) (g.bar y) := by
  ext j : 1
  simp only [bar,tensor,pair,Fintype.sum_prod_type,map_mul,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

theorem lift_pair {i : A} {j : B} {x : A → Ring} {y : B → Ring}
    (hx : b.Lift i x) (hy : g.Lift j y) : (b.tensor g).Lift (i,j) (pair x y) := by
  refine ⟨by rw [b.bar_pair,hx.1,hy.1],?_⟩
  rintro ⟨k,l⟩
  let a : Ring := if i = k then 1 else 0
  let c : Ring := if j = l then 1 else 0
  have hm : a * c = if (i,j) = (k,l) then 1 else 0 := by
    by_cases h : i = k <;> by_cases f : j = l <;> simp [a,c,h,f]
  have he : Negative ((x k-a)*c) := by
    unfold c
    split
    · rw [mul_one]; exact hx.2 _
    rw [mul_zero]; exact Negative.zero
  have hf : Negative (a*(y l-c)) := by
    unfold a
    split
    · rw [one_mul]; exact hy.2 _
    rw [zero_mul]; exact Negative.zero
  have hn : Negative (pair x y (k,l) - a*c) := by
    rw [show pair x y (k,l) - a*c = (x k-a)*(y l-c)+(x k-a)*c+a*(y l-c)
    by simp only [pair]; ring]
    exact (((hx.2 k).mul (hy.2 l)).add he).add hf
  rw [hm] at hn
  by_cases h : (i,j) = (k,l) <;> simpa only [h,↓reduceIte] using hn

end Table

end Canonical

end BMSZ.Counting.CrossAction
