import CombUnipotent.Cayley.Nilpotence

/-! # Abstract sl₂ actions and commutation with powers of a raising operator -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- We include the trivial representation. -/
structure Action (V : Type*) [AddCommGroup V] [Module ℂ V] where
  H : Module.End ℂ V
  E : Module.End ℂ V
  F : Module.End ℂ V
  ef (x : V) : E (F x) - F (E x) = H x
  he (x : V) : H (E x) - E (H x) = (2:ℂ) • E x
  hf (x : V) : H (F x) - F (H x) = -(2:ℂ) • F x

namespace Action

variable (p : Action V)

def flip : Action V where
  H := -p.H
  E := p.F
  F := p.E
  ef x := by rw [LinearMap.neg_apply,← p.ef,neg_sub]
  he x := by rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,← neg_sub',
    p.hf,neg_smul,neg_neg]
  hf x := by rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,← neg_sub',
    p.he,neg_smul]

theorem move (k : ℕ) (x : V) :
    (p.E^(k+1)) (p.F x) = p.F ((p.E^(k+1)) x) +
      ((k:ℂ)+1) • (p.H ((p.E^k) x) - (k:ℂ) • (p.E^k) x) := by
  induction k with
  | zero =>
    simp only [pow_one,pow_zero,one_apply_eq_self,Nat.cast_zero,zero_smul,sub_zero,zero_add,one_smul]
    exact (sub_eq_iff_eq_add'.mp (p.ef x))
  | succ k ih =>
    have h₁ := sub_eq_iff_eq_add'.mp (p.ef ((p.E^(k+1)) x))
    have h₂ := sub_eq_iff_eq_add'.mp (p.he ((p.E^k) x))
    rw [pow_succ',mul_apply_eq_comp,ih,map_add,h₁,map_smul,map_sub,map_smul]
    simp only [pow_succ',mul_apply_eq_comp,h₂]
    push_cast
    module

theorem nil [FiniteDimensional ℂ V] : IsNilpotent p.E :=
  weight_nilpotent (LinearMap.ext p.he) (by norm_num)

end Action

end BMSZ.Cayley
