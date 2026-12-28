import CombUnipotent.Theory.GoodIntegralOscillatorSmallDModes
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDDiff
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDDecomposition

/-! # The actual infinitesimal action on the two symplectic series -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem) (hd : P.s = .D) (hk : P.xs.sum = 2)

variable (j : Characters P.s)

variable {m : ℤ} {x y w : sectionSpace P j}

theorem evaluation (hx : mode P hd hk j m x) (a : P.R.native.K) (t : ℝ) :
    (P.factors.normalized j).compact ((P.factors.series j).τ (axis P t) x) a =
      value (character P hd hk a) m t := by
  obtain ⟨p,b,hp,he,hb⟩ := decompose P hd hk j a t
  let L := P.factors.series j
  let B := P.factors.normalized j
  have hh : L.τ a.val (L.τ (axis P t) x) = L.τ (p.val * P.R.native.K.subtype b) x :=
    by rw [← show a.val * axis P t = p.val * P.R.native.K.subtype b from hp,map_mul]; rfl
  rw [← B.translate,Subgroup.subtype_apply,hh,B.formula,he,hx,hb]
  rfl

theorem coefficient (hx : mode P hd hk j m x) (a : P.R.native.K) :
    HasDerivAt (fun t ↦ (P.factors.normalized j).compact ((P.factors.series j).τ (axis P t) x) a)
      ((((m:ℂ)+1)/2) * character P hd hk a ^ (m+2) +
        ((1-m)/2) * character P hd hk a ^ (m-2)) 0 := by
  rw [funext (evaluation P hd hk j hx a)]
  exact diff (unitary P hd hk a) m

theorem derivative (hx : mode P hd hk j m x) (hy : mode P hd hk j (m+2) y)
    (hw : mode P hd hk j (m-2) w) (f : sectionSpace P j →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f ((P.factors.series j).τ (axis P t) x))
      (f ((((m:ℂ)+1)/2) • y + ((1-(m:ℂ))/2) • w)) 0 := by
  let B := P.factors.normalized j
  obtain ⟨p⟩ := Directional.native_multiplication P.factors.chart
  obtain ⟨v,hv⟩ := Directional.induced_first B p (P.factors.natural j).continuous _
    (direction P hd) x
  have e : v = (((m:ℂ)+1)/2) • y + ((1-(m:ℂ))/2) • w := by
    apply B.inj
    apply ContinuousMap.ext
    intro a
    rw [map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,hy,hw]
    exact (hv ((ContinuousMap.evalCLM ℂ a).comp B.compact)).unique
      (coefficient P hd hk j hx a)
  rw [← e]
  exact hv f

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
