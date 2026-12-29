import CombUnipotent.Analysis.NativeRallisStarCompact

/-! # The smaller full lifts embed jointly in the reciprocal series -/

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

variable (P : SiegelProblem)
    (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
    (e : ∀ r, SiegelResidual.Image P.factors Z B r)

def lowerMap : (∀ j, Z.space j) →L[ℂ] L.X :=
  ∑ j, (e j).map.comp (ContinuousLinearMap.proj j)

theorem lowerMap_apply (x : ∀ j, Z.space j) :
    lowerMap P Z B e x = ∑ j, (e j).map (x j) := by
  simp [lowerMap]

theorem lowerMap_equivariant (g : P.R.G) (x) :
    lowerMap P Z B e (Z.action g x) = L.τ g (lowerMap P Z B e x) := by
  rw [lowerMap_apply,lowerMap_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (e j).equivariant g (x j)

variable {T : Set (P.R.G → ℂ)} (c : ∀ j, SmoothDual Z j T)
    (p : ∀ j, SiegelResidual.Projection P.factors Z B j (c j)
      (e (SiegelResidual.reverse j)))

def lowerPair (x : ∀ j, Z.space j) : (∀ j, Z.space j) →L[ℂ] ℂ :=
  ∑ i, (ContinuousLinearMap.mk ((c (SiegelResidual.reverse i)).C (x i))
    (((c (SiegelResidual.reverse i)).paired.continuous).comp
      (continuous_const.prodMk continuous_id))).comp
      (ContinuousLinearMap.proj (SiegelResidual.reverse i))

theorem lowerPair_apply (x y : ∀ j, Z.space j) :
    lowerPair P Z c x y =
      ∑ i, (c (SiegelResidual.reverse i)).C (x i) (y (SiegelResidual.reverse i)) := by
  simp [lowerPair]

theorem lowerPair_ext (x : ∀ j, Z.space j) (h : ∀ y, lowerPair P Z c x y = 0) : x = 0 := by
  have hr : Function.Injective (SiegelResidual.reverse (xs := P.xs)) :=
    fun a b he ↦ congrArg SiegelResidual.reverse he
  funext j
  apply (c (SiegelResidual.reverse j)).paired.left
  intro w
  specialize h (Pi.single (SiegelResidual.reverse j) w)
  rw [lowerPair_apply,Finset.sum_eq_single j,Pi.single_eq_same] at h
  · exact h
  · intro i _ hi
    rw [Pi.single_eq_of_ne (hr.ne hi),map_zero]
  · simp

theorem lowerMap_adjoint (x : ∀ i, Z.space i) (y : (SiegelResidual.factor P.factors).X) :
    lowerPair P Z c x (SiegelResidual.quotient P.factors Z B c e p y) =
      (scalar_pair (SiegelResidual.chart P.factors).compact B.compact).form
        P.R.dk y (lowerMap P Z B e x) := by
  rw [lowerPair_apply,lowerMap_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (p (SiegelResidual.reverse i)).adjoint (x i) y

theorem lowerMap_injective
    (hd : DenseRange (SiegelResidual.quotient P.factors Z B c e p)) :
    Function.Injective (lowerMap P Z B e) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ lowerPair_ext P Z c x (fun y ↦ ?_)
  refine closure_minimal ?_ (isClosed_eq (lowerPair P Z c x).continuous continuous_const) (hd y)
  rintro _ ⟨z,rfl⟩
  change lowerPair P Z c x (SiegelResidual.quotient P.factors Z B c e p z) = 0
  rw [lowerMap_adjoint,hx,map_zero]

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
