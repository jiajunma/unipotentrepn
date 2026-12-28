import CombUnipotent.Theory.GoodIntegralOscillatorCompactTensor

/-! # Skew polynomial subspaces are stable for the row fields -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def skewSpace (n : ℕ) : Submodule ℂ (Poly (Slot (Fin n))) where
  carrier := {p | Alternating p}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := by
    intro p q hp hq i j
    change Alternating p at hp
    change Alternating q at hq
    rw [map_add,map_add,add_add_add_comm,hp i j,hq i j,zero_add]
  smul_mem' := by
    intro c p hp i j
    change Alternating p at hp
    rw [scalar,scalar,← smul_add,hp i j,smul_zero]

theorem at_entry (r t : Point (Fin n)) : entry r t ∈ skewSpace n := by
  intro i j
  rw [entry,map_sub,map_sub,sub_add_sub_comm,antisymmetric,sub_self]

theorem skew_mul {p q : Poly (Slot (Fin n))} (hp : p ∈ skewSpace n) (hq : q ∈ skewSpace n) :
    p*q ∈ skewSpace n := by
  change Alternating p at hp
  change Alternating q at hq
  intro i j
  rw [pderiv_mul,pderiv_mul,add_add_add_comm,← add_mul,← mul_add,hp i j,hq i j,
    zero_mul,mul_zero,zero_add]

theorem stable (n : ℕ) : Proj.Stable (skewSpace n) := by
  intro r t p hp i j
  change Alternating p at hp
  have he : field (row r t) (pderiv (i,j) p) + field (row r t) (pderiv (j,i) p) = 0 := by
    have ha := combine (pderiv (j,i) p) (pderiv (i,j) p) (-1) (row r t)
    rw [neg_one_smul,sub_neg_eq_add,hp i j,neg_one_smul,sub_neg_eq_add] at ha
    rw [← ha]
    simp [field]
  rw [variation_field,variation_field,add_add_add_comm,he,zero_add]
  conv_lhs => rhs; rw [add_comm]
  rw [add_add_add_comm]
  split_ifs <;> simp [hp t j,hp i t]

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
