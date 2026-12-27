import CombUnipotent.Fock.CovariantSlices
import CombUnipotent.Fock.CovariantBoost

/-! # Real differentiation of both common-group tensor actions -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate

theorem conj_derivative {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0) :
    HasDerivAt (fun t ↦ conj (f t)) (conj z) 0 :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

namespace Curve
variable {γ : ℝ → cover} {X : Mat} (h : Curve γ X)
include h

theorem first (v : Plane) :
    HasDerivAt (fun t ↦ (act (matrix (γ t)) v).1) (act X v).1 0 :=
  ((h.2.1 0 0).mul_const v.1).add ((h.2.1 0 1).mul_const v.2)

theorem second (v : Plane) :
    HasDerivAt (fun t ↦ (act (matrix (γ t)) v).2) (act X v).2 0 :=
  ((h.2.1 1 0).mul_const v.1).add ((h.2.1 1 1).mul_const v.2)

theorem isReal : IsReal X := by
  intro v w
  have he : (fun t ↦ form (act (matrix (γ t)) v) (act (matrix (γ t)) w)) =
      (fun _ : ℝ ↦ form v w) := funext fun t ↦ matrix_preserves (γ t) v w
  have hd := ((h.first v).mul (conj_derivative (h.first w))).sub
    ((h.second v).mul (conj_derivative (h.second w)))
  change HasDerivAt (fun t ↦ form (act (matrix (γ t)) v) (act (matrix (γ t)) w)) _ 0 at hd
  rw [he,h.1,map_one,act_one,act_one] at hd
  have hu := hd.unique (hasDerivAt_const _ _)
  simp only [form,pair,bar]
  linear_combination hu

theorem polarized {I J : Type} [Fintype I] [Fintype J] (v : (I ⊕ J) → Plane) :
    HasDerivAt (fun t ↦ embed (fun s ↦ act (matrix (γ t)) (v s)))
      (standard X (embed v)) 0 := by
  rw [standard_real h.isReal,hasDerivAt_pi]
  rintro ⟨s,e⟩
  have hx := h.first (v s)
  have hy := h.second (v s)
  cases s <;> cases e
  · exact hx.prodMk (conj_derivative hx)
  · exact (conj_derivative hy).prodMk hy
  · exact (conj_derivative hx).prodMk hx
  · exact hy.prodMk (conj_derivative hy)

open Signature

theorem upper_derivative (Z : Product upper middle) :
    HasDerivAt (fun t ↦ embed (upperIndex.read
      (ordinary upper middle (1,identify.symm (γ t)) Z)))
      (standard X (embed (upperIndex.read Z))) 0 := by
  have he (t : ℝ) : upperIndex.read (ordinary upper middle (1,identify.symm (γ t)) Z) =
      (fun s ↦ act (matrix (γ t)) (upperIndex.read Z s)) := by
    funext s
    rw [upper_action,MulEquiv.apply_symm_apply]
  simp only [he]
  exact h.polarized _

theorem lower_derivative (Z : Product middle circle) :
    HasDerivAt (fun t ↦ embed (lowerRead
      (ordinary middle circle (identify.symm (γ t),1) Z)))
      (standard X (embed (lowerRead Z))) 0 := by
  have he (t : ℝ) : lowerRead (ordinary middle circle (identify.symm (γ t),1) Z) =
      (fun s ↦ act (matrix (γ t)) (lowerRead Z s)) := by
    funext s
    rw [lower_action,MulEquiv.apply_symm_apply]
  simp only [he]
  exact h.polarized _

end Curve

end BMSZ.UnitaryFock.Covariant
