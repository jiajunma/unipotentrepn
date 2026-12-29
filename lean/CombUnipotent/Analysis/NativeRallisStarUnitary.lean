import CombUnipotent.Analysis.NativeRallisStarMetric

/-! # An invariant positive form on the full upper sum -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}

theorem untwist_rank {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] {σ : R.G →* (X →L[ℂ] X)}
    (χ : UnitaryCharacter R.G) (h : CW.Rank R (χ.twist σ)) : CW.Rank R σ := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  let ξ : R.G →* ℂ :=
    { toFun := fun g ↦ χ.val g⁻¹
      map_one' := by rw [inv_one,map_one]
      map_mul' := fun g h ↦ by rw [mul_inv_rev,map_mul,mul_comm] }
  have hc : Continuous (fun k : R.native.K ↦ ξ (R.native.K.subtype k)⁻¹) :=
    (χ.cont.comp continuous_inv).comp continuous_subtypeVal.inv
  have ht := OpenCell.Compact.twist (χ := ξ) h hc
  have he : (fun g ↦ ξ g • χ.twist σ g) = ⇑σ := by
    funext g
    change χ.val g⁻¹ • χ.val g • σ g = _
    rw [smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  rwa [he] at ht

variable (P : SiegelProblem)

theorem row_unitary (hc : P.s = .Cstar) (i : Cases P.s P.xs) (e : Copy P.factors i) :
    UnitaryForm (fun g ↦ P.family.action i g)
      (Average.haar (P.family.d i) (SiegelVacuum.upper P.setup i P.family)) := by
  let f := (SiegelResidual.firstMap P.factors).comp e.map
  have ha := CW.ModuleOf.lift (P.family.d i) (P.family.phase i)
  have hb := CW.factor_module P.factors
  have hm := Ordinary.pull (CW.ModuleOf.twist (P.family.χ i) ha) hb
    (CW.scalar_rank (SiegelResidual.chart P.factors) hb)
    f (fun g x ↦ congrFun (e.equivariant g x) (first P.s))
    ((SiegelResidual.first_injective P.factors hc).comp e.injective)
  exact unitary_twist (Orbital.haar_unitary (SiegelVacuum.upper P.setup i P.family)
    (P.family.phase i) (SiegelSeed.nativeFrame P.factors.chart.frame.native)
    (untwist_rank (P.family.χ i) hm)) (P.family.χ i)

theorem upper_unitary (hc : P.s = .Cstar) (e : ∀ i, Copy P.factors i) :
    ∃ H, UnitaryForm (fun g ↦ CW.upperAction P.family g) H :=
  ⟨_,unitary_sum (fun i ↦ Average.haar (P.family.d i)
    (SiegelVacuum.upper P.setup i P.family)) P.family.action (fun i ↦ row_unitary P hc i (e i))⟩

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
