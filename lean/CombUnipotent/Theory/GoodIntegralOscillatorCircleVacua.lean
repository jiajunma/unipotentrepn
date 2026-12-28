import CombUnipotent.Theory.GoodIntegralOscillatorCircleKernel

/-! # The two oscillator vacuum lines yield the first determinant powers -/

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

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable (P : SiegelProblem) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)

open StarExact.IntegralTests
open SiegelResidual (chart)
variable (p : (∀ i, P.family.space i) →L[ℂ] (SiegelResidual.factor P.factors).X)
  (hp : Function.Injective p)
  (he : ∀ g x, p (piAct P.family.action g x) = (SiegelResidual.factor P.factors).τ g (p x))

include hc hk hp he

theorem vacuum (b : Bool) :
    ∃ v ∈ p.range, v ≠ 0 ∧ ∀ k : P.R.native.K,
      (SiegelResidual.factor P.factors).τ k.val v =
        SiegelRankOne.det P.R k ^ SiegelRankOne.sign b • v := by
  obtain ⟨i,rfl⟩ := (SiegelRankOne.bijective hc hk).surjective b
  let x := SiegelRankOne.vector P.family i
  let w := Pi.single (M := P.family.space) i x
  refine ⟨p w,⟨w,rfl⟩,fun hz ↦ ?_,fun k ↦ ?_⟩
  · have h := congrFun (hp (hz.trans (map_zero p).symm)) i
    exact SiegelRankOne.nonvanishing i P.family P.setup (by simpa [w,x] using h)
  rw [← he,← map_smul]
  apply congrArg p
  funext j
  change P.family.action j k.val (w j) = (_ : ℂ) • w j
  by_cases h : j = i
  · subst j
    simp only [w,Pi.single_eq_same]
    exact SiegelRankOne.determinant hc hk i (SiegelRankOne.plain P hc hk) k
  simp only [w,Pi.single_eq_of_ne h,map_zero,smul_zero]

theorem first (b : Bool) (x : (SiegelResidual.factor P.factors).X)
    (hx : mode (chart P.factors) (SiegelRankOne.sign b) x) : x ∈ p.range := by
  obtain ⟨v,hv,hn,hw⟩ := vacuum P hc hk p hp he b
  let B := SiegelResidual.chart P.factors
  let c := B.compact v 1
  have eq : v = c • x := by
    apply B.inj
    apply ContinuousMap.ext
    intro a
    erw [← B.translate v,hw a,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,
      smul_eq_mul,hx,mul_comm]
  have hc' : c ≠ 0 := fun h ↦ hn (eq.trans (by rw [h,zero_smul]))
  exact cancel hc' (eq ▸ hv)

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
