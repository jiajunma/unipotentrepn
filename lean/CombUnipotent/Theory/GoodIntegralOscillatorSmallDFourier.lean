import CombUnipotent.Theory.GoodIntegralOscillatorSmallDLine

/-! # Classifying compact irreducibles in the two scalar section spaces -/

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

open SiegelBarrier (Stable Simple Coefficient)
variable {V W : Submodule ℂ (sectionSpace P j)}

include hd hk

theorem isolate_mode (hV : Simple (P.factors.series j) V) :
    ∃ m : ℤ, ∃ x ∈ V, x ≠ 0 ∧ weight P hd hk j m x := by
  let χ := character P hd hk
  let B := P.factors.normalized j
  have : FiniteDimensional ℂ V := hV.finite
  have hcl : IsClosed (V : Set (sectionSpace P j)) := V.isClosed_of_finiteDimensional
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp hV.nonzero
  by_contra! hi
  apply hx'
  apply B.inj
  rw [map_zero]
  apply SiegelFourier.unique χ (continuous P hd hk) P.R.dk (unitary P hd hk)
  · exact fun a b h ↦ congrArg (B.compact x) (inj P hd hk h)
  intro n
  obtain ⟨y,hy,he⟩ := Circle.project B (P.factors.natural j) χ (continuous P hd hk) x n
  have hmem : y ∈ V := by
    have := Moment.separating_quotient hcl
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro f
    rw [map_zero]
    refine (hy (f.comp V.mkQL)).trans ?_
    refine (integral_congr_ae (g := fun _ ↦ (0:ℂ)) (Filter.Eventually.of_forall ?_)).trans
      (integral_zero _ _)
    intro a
    have hz : V.mkQL _ = 0 := (Submodule.Quotient.mk_eq_zero V).mpr (hV.stable a x hx)
    exact (congrArg (fun z ↦ χ a ^ n * f z) hz).trans (by rw [map_zero,mul_zero])
  have heig : weight P hd hk j (-n) y := by
    intro a
    apply B.inj
    ext b
    rw [← Subgroup.subtype_apply,SiegelFourier.translate,he,map_smul,smul_apply,
      smul_eq_mul,he,map_mul,mul_zpow]
    change χ b ^ (-n) * χ a ^ (-n) * _ = χ a ^ (-n) * (χ b ^ (-n) * _)
    ring
  have hy0 : y = 0 := by
    by_contra h
    exact hi (-n) y hmem h heig
  simpa only [hy0,map_zero,zero_apply,map_one,one_zpow,one_mul]
    using (he 1).symm

theorem classify (hV : Simple (P.factors.series j) V) :
    ∃ z, SiegelBarrier.Weight (offset P j) z ∧ label P hd hk j z V := by
  obtain ⟨m,x,hx,hn,he⟩ := isolate_mode P hd hk j hV
  refine ⟨fun _ ↦ m+1,⟨antitone_const,fun _ ↦ occurs P hd hk j he hn⟩,?_⟩
  rw [line_eq P hd hk j hV hx he hn]
  intro v hv
  simp only [add_sub_cancel_right]
  exact spans P hd hk j he v hv

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
