import CombUnipotent.Fock.Operators

/-! # Vanishing with one negative copy and at least two positive copies -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

variable {I : Type} [Fintype I] [DecidableEq I]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {f : Poly I Unit →ₗ[ℂ] V} {a b : ℂ}

omit [DecidableEq I] in
theorem vacuum_shift (hi : 1 < Fintype.card I) (k : ℕ × ℕ → ℕ)
    (x : Degrees I) (u : Degrees Unit) (hz : k (u ()) = 0) :
    weight k x u ≠ 0 := by
  simp only [weight,Fintype.sum_unique,hz,Nat.cast_zero,sub_zero,Fintype.card_unit,Nat.cast_one]
  intro he
  rw [← Nat.cast_sum] at he
  have hr := congrArg Complex.re he
  simp only [div_eq_mul_inv,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.natCast_re,
    Complex.one_re,Complex.zero_re] at hr
  norm_num at hr
  have hh : (1 : ℝ) < Fintype.card I := by exact_mod_cast hi
  have hn : (0 : ℝ) ≤ ∑ i, (k (x i) : ℝ) := by positivity
  linarith

namespace Kills
variable (h : Kills f a b) (hi : 1 < Fintype.card I) (hb : b ≠ 0)

omit [DecidableEq I] in
include hi in
theorem boundary (k : ℕ × ℕ → ℕ) (x : Degrees I) (u : Degrees Unit)
    (hk : k (u ()) = 0) (ht : ∀ p, f (torus k p) = 0) :
    f (mon x u) = 0 := by
  have hs := ht (mon x u)
  rw [torus,on_mon,map_smul] at hs
  exact (smul_eq_zero.mp hs).resolve_left (vacuum_shift hi k x u hk)

include h hi hb in
theorem all_monomials (x : Degrees I) (u : Degrees Unit) : f (mon x u) = 0 := by
  induction u using WellFounded.induction (measure (fun w : Degrees Unit ↦ (w ()).1)).wf
      generalizing x with
  | h u ih =>
    by_cases hu : (u ()).1 = 0
    · exact boundary hi Prod.fst x u hu h.first
    by_cases hv : (u ()).2 = 0
    · exact boundary hi Prod.snd x u hv h.second
    let v := lower u ()
    have hvu : raise v () = u := by
      funext i
      cases i
      simp only [v,raise,lower,Function.update_self,Prod.ext_iff]
      change (u ()).1 - 1 + 1 = (u ()).1 ∧ (u ()).2 - 1 + 1 = (u ()).2
      omega
    have hlt : (measure fun w : Degrees Unit ↦ (w ()).1).rel v u := by
      change (v ()).1 < (u ()).1
      simp only [v,lower,Function.update_self]
      omega
    have he := h.lowering (mon x v)
    simp only [root,on_mon,Fintype.sum_unique,hvu,map_add,map_smul,map_sum,ih v hlt,
      smul_zero,sum_const_zero,zero_add] at he
    exact (smul_eq_zero.mp he).resolve_left hb

include h hi hb in
theorem zero : f = 0 := ext_mon fun x u ↦ h.all_monomials hi hb x u

end Kills

end BMSZ.UnitaryFock
