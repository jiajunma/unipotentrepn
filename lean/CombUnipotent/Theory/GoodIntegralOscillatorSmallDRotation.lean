import CombUnipotent.Theory.GoodIntegralOscillatorSmallDCharacter
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDBlock

/-! # The compact group is the full circle of rotations -/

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

theorem line_det {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (hr : finrank ℂ X = 1) (f : End ℂ X) (x : X) : f x = LinearMap.det f • x := by
  by_cases hx : x = 0
  · rw [hx,map_zero,smul_zero]
  have h (y : X) : ∃ a : ℂ, a • x = y :=
    Submodule.mem_span_singleton.mp
      (show y ∈ ℂ ∙ x by rw [(finrank_eq_one_iff_of_ne_zero x hx).mp hr]; trivial)
  obtain ⟨c,hc⟩ := h (f x)
  have e : f = c • (LinearMap.id : End ℂ X) := by
    ext y
    obtain ⟨a,rfl⟩ := h y
    rw [map_smul,← hc,LinearMap.smul_apply,LinearMap.id_apply,smul_comm a]
  rw [e,LinearMap.det_smul,LinearMap.det_id,hr,pow_one,mul_one]
  rfl

include hd hk

theorem acts (a : P.R.native.K) :
    Scalar P.R.space (rep P.R a.val) (character P hd hk a) := by
  intro x
  have h : finrank ℂ (Fock.P P.R.space) = 1 := rank P hd hk
  have ha := line_det h (Fock.posK (rep P.R a.val) a.prop) x
  erw [Fock.posK_det (rep P.R a.val) a.prop] at ha
  exact congrArg Subtype.val ha

theorem inj : Function.Injective (character P hd hk) := by
  intro a b h
  apply Subtype.ext
  apply (P.family.phase P.factors.k).large.standard.faithful (by rw [ambient P hd]; decide)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact (scalar (grade P hd) (symplectic P hd) (acts P hd hk a) x).trans
    (by rw [h]; exact (scalar (grade P hd) (symplectic P hd) (acts P hd hk b) x).symm)

theorem onto {z : ℂ} (hz : conj z * z = 1) :
    ∃ a : P.R.native.K, character P hd hk a = z := by
  obtain ⟨g,hg,hg'⟩ := rotation (grade P hd) hz
  obtain ⟨a,rfl⟩ := P.R.onto g
  refine ⟨⟨a,hg⟩,(determinant hg hg').trans ?_⟩
  rw [rank P hd hk,pow_one]

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
