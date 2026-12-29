import CombUnipotent.Howe.WeylActual

/-!
# Real and imaginary skew matrices in a real covering chart

The involution defining the actual form splits every complex skew
endomorphism uniquely into two matrices in the real chart.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
open Orbit.MYD _root_.ACResult Orbit.Levi
open Counting.Continuation BMSZ.Theory.Annihilator
open BMSZ.Howe BMSZ.Howe.CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] GoodOscillator.separates
open Complex (I)
variable (d : S.CoverData)

def skewChart : realLie d →ₗ[ℝ] matrixLie S.space where
  toFun := unchart d
  map_add' X Y := Subtype.ext (map_add (matrices S.space).symm X.val Y.val)
  map_smul' a X := Subtype.ext (map_smul (matrices S.space).symm a X.val)

theorem skewChart_lie (X Y : realLie d) :
    skewChart d ⁅X,Y⁆ = ⁅skewChart d X,skewChart d Y⁆ := by
    apply Subtype.ext
    change (matrices S.space).symm (X.val * Y.val - Y.val * X.val) = _
    rw [map_sub,map_mul,map_mul]
    rfl

theorem skewChart_fixed (X : realLie d) :
    S.space.sigma (skewChart d X).val = (skewChart d X).val := by
  obtain ⟨_,Y,hY,rfl⟩ := X
  rw [show skewChart d ⟨_,Y,hY,rfl⟩ = _ from unchart_tangent d ⟨Y,hY⟩]
  exact (S.space.sigma_eq_iff _).mpr hY.2

theorem skewChart_inj : Function.Injective (skewChart d) :=
  fun _ _ h ↦ Subtype.ext ((matrices S.space).symm.injective (congrArg Subtype.val h))

def skewPair : realLie d × realLie d →ₗ[ℝ] matrixLie S.space where
  toFun z := skewChart d z.1 + I • skewChart d z.2
  map_add' z w := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' a z := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,RingHom.id_apply]
    rw [smul_comm I a]

theorem skewPair_inj : Function.Injective (skewPair d) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  have he : (skewChart d x).val + I • (skewChart d y).val = 0 := congrArg Subtype.val h
  have he' := congrArg S.space.sigma he
  rw [sigma_add,S.space.sigma_smul,skewChart_fixed,skewChart_fixed,
    Complex.conj_I,neg_smul,sigma_zero] at he'
  have hx : (skewChart d x).val = 0 := by
    have e := congrArg₂ (· + ·) he he'
    rw [add_add_add_comm,add_neg_cancel,add_zero,add_zero,← two_smul ℂ] at e
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  rw [hx,zero_add] at he
  have hy := (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  exact Prod.ext (skewChart_inj d ((Subtype.ext hx : skewChart d x = 0).trans
    (map_zero _).symm)) (skewChart_inj d ((Subtype.ext hy : skewChart d y = 0).trans
    (map_zero _).symm))

end BMSZ.Theory.Paper.Howe
