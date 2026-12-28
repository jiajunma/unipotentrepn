import CombUnipotent.Theory.GoodIntegralOscillatorPfNormalized
import CombUnipotent.Theory.GoodIntegralOscillatorPfCommutator

/-! # The differential in the last principal pair has the preceding determinant weight -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {n : ℕ} (i : Fin n) {p : Poly (Slot (Fin n))}
  (h : Relative (head (i.val+1)) p)

include h

theorem raising (r t : Point (Fin n)) (hrt : r.1 < t.1) :
    field (row r t) (pderiv (diagonal i) p) = 0 := by
  have he := variation_field (p := p) (i,false) (i,true) r t
  rw [(h.highest (lower _)).raise r t hrt,map_zero] at he
  by_cases hr : r.1 = i
  · have ht : ¬ head (i.val+1) t.1 := by
      rw [hr] at hrt
      exact Nat.not_lt.mpr (Fin.lt_def.mp hrt)
    have h₁ := (h.support t ht (i,true)).1
    have h₂ := (h.support t ht (i,false)).2
    simp only [h₁,h₂,ite_self,add_zero] at he
    exact he.symm
  have hn (b : Bool) : r ≠ (i,b) := fun e ↦ hr (congrArg Prod.fst e)
  rw [ite_eq_right (hn _),ite_eq_right (hn _),add_zero,add_zero] at he
  exact he.symm

theorem degree (r : Point (Fin n)) :
    field (row r r) (pderiv (diagonal i) p) =
      (if head i.val r.1 then (1:ℂ) else 0) • pderiv (diagonal i) p := by
  have he := variation_field (p := p) (i,false) (i,true) r r
  rw [(h.highest (lower _)).weight,scalar] at he
  by_cases hr : r.1 = i
  · rcases r with ⟨j,b⟩
    change j = i at hr
    subst j
    cases b <;> simp [head] at he ⊢ <;> exact he
  have hn (b : Bool) : r ≠ (i,b) := fun e ↦ hr (congrArg Prod.fst e)
  rw [ite_eq_right (hn _),ite_eq_right (hn _),add_zero,add_zero] at he
  have hh : head (i.val+1) r.1 ↔ head i.val r.1 :=
    Nat.lt_succ_iff.trans (le_iff_lt_or_eq.trans (or_iff_left (fun e ↦ hr (Fin.ext e))))
  simp only [hh] at he
  exact he.symm

theorem previous :
    Highest (pderiv (diagonal i) p) (fun r ↦ if head i.val r.1 then 1 else 0) :=
  ⟨skew_partial h.skew _,raising i h,degree i h⟩

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
