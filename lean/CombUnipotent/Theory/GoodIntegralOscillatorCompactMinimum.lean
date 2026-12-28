import CombUnipotent.Theory.GoodIntegralOscillatorCompactHeight

/-! # Every nonzero stable skew space has a highest vector -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Compact

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

def Lowest (U : Submodule ℂ (Poly (Slot (Fin n)))) (m : Exponents (Fin n)) :=
  ∀ q ∈ U, ∀ d, q.coeff d ≠ 0 → height m ≤ height d

theorem JointWeight.raising (h : JointWeight p m) (hu : Proj.Stable U) (hp : p ∈ U)
    (hm : Lowest U m) (i j : Point (Fin n)) (hij : i.1 < j.1) :
    field (row i j) p = 0 := by
  apply MvPolynomial.ext
  intro d
  suffices hd : (field (row i j) p).coeff d = 0 by simpa using hd
  by_contra hn
  have hr := hm _ (hu i j p hp) d hn
  have ha (s : Point (Fin n)) : (pderiv (j,s) p * X (i,s)).coeff d = 0 := by
    by_contra ht
    exact hr.not_gt (h.descent (Nat.add_lt_add_right hij _) ht)
  have hb (s : Point (Fin n)) : (pderiv (s,j) p * X (s,i)).coeff d = 0 := by
    by_contra ht
    exact hr.not_gt (h.descent (Nat.add_lt_add_left hij _) ht)
  apply hn
  rw [field_row]
  simp only [AddMonoidAlgebra.coeff_add,add_apply,coeff_sum,ha,hb,Finset.sum_const_zero,add_zero]

theorem highest_in (hu : Proj.Stable U) (hs : U ≤ skewSpace n) (hn : U ≠ ⊥) :
    ∃ q ∈ U, q ≠ 0 ∧ ∃ χ, Highest q χ := by
  obtain ⟨p,hp,hp'⟩ := U.ne_bot_iff.mp hn
  obtain ⟨d,hd⟩ := lead Pivot hp'
  let S := {m : Exponents (Fin n) | ∃ q ∈ U, q.coeff m ≠ 0}
  obtain ⟨m,⟨q,hq,hq'⟩,hmin⟩ :=
    (measure height).wf.has_min S ⟨d,p,hp,hd.1⟩
  have hm : Lowest U m := fun r hr b hb ↦ le_of_not_gt (hmin b ⟨r,hr,hb⟩)
  obtain ⟨f,hf,hf',h⟩ := select hu hq hq'
  exact ⟨f,hf,fun he ↦ hf' (by simp [he]),fun i ↦ (degree m i : ℂ),
    hs hf,h.raising hu hf hm,h⟩

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
