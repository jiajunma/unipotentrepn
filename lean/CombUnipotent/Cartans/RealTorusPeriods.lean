import CombUnipotent.Cartans.RealTorusLoops
import CombUnipotent.Cartans.RealTorusDifferential

/-! # Circle generators and the actual exponential period condition -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines Complex
variable {t s r : ℕ} {A : Type} [Fintype A]

def circleWeight (w : Axes t s r A → ℤ) : Circles t s r → ℤ
  | .inl i => w (inl (i,false)) + w (inl (i,true))
  | .inr k => w (inr (inl k))

theorem pairing_loop (w : Axes t s r A → ℤ) (n : Circles t s r → ℤ) :
    pairing w (loop n) = ((∑ i, circleWeight w i * n i : ℤ) : ℂ) * (π * I) := by
  simp only [pairing,loop,Doubled,Axes,Circles,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,turns,circleWeight,Int.cast_sum,Int.cast_add,Int.cast_mul,
    mul_zero,sum_const_zero,add_zero,add_mul,sum_mul,turn]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring

def Periodic (w : Axes t s r A → ℤ) : Prop :=
  ∀ v, exponential v = 1 → exp (pairing w v) = 1

theorem periodic_iff (w : Axes t s r A → ℤ) :
    Periodic w ↔ ∀ i, Even (circleWeight w i) := by
  constructor
  · intro h i
    let n (j) : ℤ := if j = i then 1 else 0
    have he := h (loop n) (exp_loop n)
    rw [pairing_loop,exp_intCast_mul,exp_pi_mul_I,neg_one_zpow_eq_ite] at he
    simp only [n,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at he
    split at he
    · assumption
    · norm_num at he
  · intro h v hv
    obtain ⟨n,rfl⟩ := (kernel _).mp hv
    rw [pairing_loop,exp_intCast_mul,exp_pi_mul_I]
    exact (even_sum _ fun j _ ↦ (h j).mul_right (n j)).neg_one_zpow

theorem Periodic.independent {w : Axes t s r A → ℤ} (hw : Periodic w)
    {u v : Tangent t s r A} (h : exponential u = exponential v) :
    exp (pairing w u) = exp (pairing w v) := by
  have he := hw _ ((same_log _ _).mp h)
  rwa [pairing_sub,exp_sub,div_eq_one_iff_eq (exp_ne_zero _)] at he

theorem Differential.periodic {χ : Diagonal t s r A →* ℂ} {w : Axes t s r A → ℤ}
    (h : Differential χ w) : Periodic w := by
  intro v hv
  rw [← (differential_iff _ _).mp h v,hv,map_one]

end BMSZ.Counting.RealTorus
