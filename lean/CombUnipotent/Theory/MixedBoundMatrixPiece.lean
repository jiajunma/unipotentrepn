import CombUnipotent.Theory.MixedBoundMatrixComplex

/-! # The linear symbols modulo scalars in the enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing


theorem first_piece (w : R) (hw : w ∈ (PBW v).V) :
    ∃ (c : ℂ) (X Y : real S.space),
      w = c • (1:R) + (liftReal v X + Complex.I • liftReal v Y) := by
  obtain ⟨t,ht,rfl⟩ := hw
  change t ∈ Submodule.span ℂ (insert 1 (Set.range (inclusion (realLie v.cover)))) at ht
  change ∃ (c : ℂ) (X Y : real S.space),
    v.iso.symm t = c • (1:R) + (liftReal v X + Complex.I • liftReal v Y)
  induction ht using Submodule.span_induction with
  | zero => exact ⟨0,0,0,by simp [lift_zero]⟩
  | mem x hx =>
    rcases hx with rfl|⟨⟨_,X,hX,rfl⟩,rfl⟩
    · exact ⟨1,0,0,by simp [lift_zero]⟩
    refine ⟨0,⟨X,hX⟩,0,?_⟩
    rw [zero_smul,zero_add,lift_zero,smul_zero,add_zero]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨c,X,Y,hx⟩ := hx
    obtain ⟨d,U,V,hy⟩ := hy
    exact ⟨c+d,X+U,Y+V,by rw [map_add,hx,hy,lift_add,lift_add,smul_add,add_smul]; abel⟩
  | smul z x _ hx =>
    obtain ⟨c,X,Y,hx⟩ := hx
    exact ⟨z*c,_,_,by rw [map_smul,hx,smul_add,smul_smul,complex_lift]⟩

theorem separate_real (X Y : real S.space) (h : X.val + Complex.I • Y.val = 0) :
    X = 0 ∧ Y = 0 := by
  have ht : X.val - Complex.I • Y.val = 0 := by
    have he := congrArg S.space.sigma h
    rw [sigma_add,ClassicalSpace.sigma_smul,Complex.conj_I,neg_smul,
      (S.space.sigma_eq_iff _).mpr X.prop.2,(S.space.sigma_eq_iff _).mpr Y.prop.2,
      ← sub_eq_add_neg] at he
    exact he.trans ((S.space.sigma_eq_iff _).mpr (real S.space).zero_mem.2)
  have hx : X.val = 0 := by
    apply (smul_eq_zero.mp (show (2:ℂ) • X.val = 0 by
      rw [two_smul,show X.val+X.val = X.val + Complex.I • Y.val +
        (X.val - Complex.I • Y.val) by abel,h,ht,add_zero])).resolve_left
    norm_num
  rw [hx,zero_add] at h
  exact ⟨Subtype.ext hx,Subtype.ext ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)⟩

end BMSZ.Theory.MixedBound
