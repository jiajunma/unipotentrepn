import CombUnipotent.Theory.GoodIntegralOscillatorVariationFactor

/-! # Converting graph velocities to skew polynomial fields -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Variation
open Skew Skew.Compact Skew.Compact.Casimir
open Complex (I)
variable {n : ℕ} {p : Poly (Slot (Fin n))} {Z : Slot (Fin n) → ℂ}
  (u v : Point (Fin n))

def half (Z : Slot (Fin n) → ℂ) (j : Slot (Fin n)) := Z j / 2

def cross (u v : Point (Fin n)) (Z : Slot (Fin n) → ℂ) (j : Slot (Fin n)) :=
  Z (u,j.1) * Z (v,j.2) - Z (v,j.1) * Z (u,j.2)

variable (hz : ∀ i j, Z (i,j) = -Z (j,i))
include hz

theorem at_entry : eval (half Z) (entry u v) = Z (u,v) := by
  rw [entry,map_sub,eval_X,eval_X,half,half,hz v u]
  ring

theorem field_value (p : Poly (Slot (Fin n))) :
    eval (half Z) (quadratic u v p) =
      ∑ r, ∑ s, Z (u,r) * Z (v,s) * eval (half Z) (pderiv (r,s) p) := by
  simp only [quadratic,map_sum,map_mul,at_entry _ _ hz]

theorem rate_skew (hp : Alternating p) :
    rate (half Z) (cross u v Z) p = 2 * eval (half Z) (quadratic u v p) := by
  rw [rate,Fintype.sum_prod_type,field_value u v hz]
  simp only [cross,sub_mul,Finset.sum_sub_distrib]
  have he : (∑ r, ∑ s, Z (v,r) * Z (u,s) * eval (half Z) (pderiv (r,s) p)) =
      -(∑ r, ∑ s, Z (u,r) * Z (v,s) * eval (half Z) (pderiv (r,s) p)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [eq_neg_of_add_eq_zero_left (hp s r),map_neg]
    ring
  rw [he,sub_neg_eq_add,two_mul]

end Variation
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
