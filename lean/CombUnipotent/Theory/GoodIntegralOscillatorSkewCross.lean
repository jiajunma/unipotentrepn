import CombUnipotent.Theory.GoodIntegralOscillatorSkewPivot

/-! # A maximal monomial cannot contain a crossing variable -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

variable {p : Poly (Slot ι)} {m : Exponents ι} {i : ι}
  (hm : Lead Pivot p m) (ha : Alternating p)

omit [Fintype ι] in
include ha in
theorem flip {t u : Point ι} {d : Exponents ι} (h : (pderiv (t,u) p).coeff d ≠ 0) :
    (pderiv (u,t) p).coeff d ≠ 0 := by
  intro he
  have hw := congrArg (fun x : Poly (Slot ι) ↦ x.coeff d) (ha t u)
  simp [he] at hw
  exact h hw

include hm ha

theorem reverse : m ((i,true),(i,false)) = 0 := by
  by_contra hx
  obtain ⟨d,rfl⟩ := cut hx
  have h := flip ha ((detected _ _ _).mpr hm.1)
  exact (detected _ _ _ |>.mp h) (above hm (advance (by simp [Pivot]) (by simp [Pivot]) d))

theorem cross {t u : Point ι} (hu : u.1 = i)
    (h : ∀ b, field (row (i,b) t) p = 0)
    {d : Exponents ι} (hd : score Pivot m < score Pivot (d + Finsupp.single (diagonal i) 1)) :
    (pderiv (t,u) p).coeff d = 0 := by
  rcases u with ⟨j,b⟩
  change j = i at hu
  subst j
  cases b
  · have hx := right_pivot hm hd (i := i) t
    rw [h,coeff_mul_X] at hx
    by_contra hy
    exact flip ha hy (by simpa using hx.symm)
  have hx := left_pivot hm hd (i := i) t
  rw [h,coeff_mul_X] at hx
  simpa using hx.symm

theorem incident {t u : Point ι} (he : t.1 ≠ u.1)
    (h : ∀ b, field (row (u.1,b) t) p = 0) : m (t,u) = 0 ∧ m (u,t) = 0 := by
  constructor
  · by_contra hx
    obtain ⟨d,rfl⟩ := cut hx
    have hd := advance (D := Pivot) (i := (t,u)) (j := diagonal u.1)
      (fun h ↦ he h.1) (by simp [Pivot]) d
    exact (detected _ _ _ |>.mpr hm.1) (cross hm ha rfl h hd)
  by_contra hx
  obtain ⟨d,rfl⟩ := cut hx
  have hd := advance (D := Pivot) (i := (u,t)) (j := diagonal u.1)
    (fun h ↦ he h.1.symm) (by simp [Pivot]) d
  exact flip ha ((detected _ _ _).mpr hm.1) (cross hm ha rfl h hd)

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
