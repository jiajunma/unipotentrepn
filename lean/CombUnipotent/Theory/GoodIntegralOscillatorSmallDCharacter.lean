import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis

/-! # The compact grading determinant in the smallest even orthogonal problem -/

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

include hd

theorem ambient : P.R.sig.kind = .C :=
  SiegelBoundary.real_kind (F := P.family) P.factors.k hd

theorem symplectic : P.R.space.ε = -1 := by
  rw [P.R.native.matched.eps,Polar.Lie.sign,Polar.Lie.diagonal,ambient P hd]
  rfl

theorem grade : P.R.space.d = -1 :=
  SiegelPowers.Signatures.grading P (.inr (.inl hd))

include hk

theorem rank : P.R.space.gradingSignature.1 = 1 := by
  rw [SiegelPowers.Signatures.rank P (.inr (.inl hd)),hd,hk]
  rfl

theorem line : ∃ i, ∀ a : P.R.native.K,
    SiegelRankOne.det P.R a = SiegelSeed.vacuum (P.family.d i) a.val := by
  have h : ((0,2),false) ∈ SectionTen.tests P.s P.xs.sum := by
    rw [hd,hk]
    decide
  let i : Cases P.s P.xs := ⟨_,h⟩
  refine ⟨i,fun a ↦ ?_⟩
  rw [SiegelPowers.Signatures.value P (.inr (.inl hd)) i,SiegelFrobenius.symplectic P i hd]
  change _ = _ ^ (-(((0:ℤ)-2) / 2))
  norm_num

def character (hd : P.s = .D) (hk : P.xs.sum = 2) : P.R.native.K →* ℂ where
  toFun := SiegelRankOne.det P.R
  map_one' := by
    obtain ⟨i,hi⟩ := line P hd hk
    exact (hi 1).trans (vacuum_one _)
  map_mul' a b := by
    obtain ⟨i,hi⟩ := line P hd hk
    rw [hi,hi,hi]
    exact vacuum_left _ a.prop _

theorem continuous : Continuous (character P hd hk) := by
  obtain ⟨i,hi⟩ := line P hd hk
  change Continuous (SiegelRankOne.det P.R)
  rw [funext hi]
  exact (vacuum_continuous _).comp continuous_subtypeVal

theorem unitary (a : P.R.native.K) : ‖character P hd hk a‖ = 1 := by
  obtain ⟨i,hi⟩ := line P hd hk
  change ‖SiegelRankOne.det P.R a‖ = 1
  rw [hi]
  exact vacuum_unit _ a.prop

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
