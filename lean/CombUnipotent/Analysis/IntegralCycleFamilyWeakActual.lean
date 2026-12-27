import CombUnipotent.Analysis.IntegralCycleFamilyWeakCokernel

/-! # The weak cycle as a forgetful image of the actual bounded assignment -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

open StarExact StarExact.IntegralTests

variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)

/-- The weak assignment on a fixed bounded domain records the underlying
group action and the forgetful image of its actual marked class. -/
def has {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (t : A.G → X →L[ℂ] X) (u : SYD.Cycle) : Prop :=
  ∃ (π : A.G →* (X →L[ℂ] X)) (v : MarkedCycle),
    ⇑π = t ∧ (assignment d xs).has π v ∧ MYD.forget v = u

def actual : WeakAC.{0} A.G where
  has := has d xs
  equiv := by
    rintro X Y _ _ _ _ _ _ _ _ _ _ ⟨t,v,rfl,hv,rfl⟩ ⟨r,w,rfl,hw,rfl⟩ e he
    have := hv.2.1.group
    have := hw.2.1.separated
    exact congrArg MYD.forget (equiv hv hw e he)
  sum := by
    intro I _ X _ _ _ t v h
    choose π w he hw hf using h
    have ht : (fun i ↦ ⇑(π i)) = t := funext he
    obtain ⟨r,hr,h⟩ := marked_sum d hw
    refine ⟨r,_,hr.trans (congrArg piAct ht),h,?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hf i
  quotient := by
    rintro X Y _ _ _ _ _ _ _ _ _ _ _ ⟨t,v,rfl,hv,rfl⟩ ⟨r,w,rfl,hw,rfl⟩ f hf he
    have := hv.2.1.group
    have := hw.2.1.separated
    exact ⟨cok he,_,rfl,cokernel hv hw hf he,map_sub MYD.forget w v⟩

theorem forgets {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : A.G →* (X →L[ℂ] X)} {v : MarkedCycle}
    (h : (assignment d xs).has t v) :
    (actual d xs).has t (MYD.forget v) := ⟨t,v,rfl,h,rfl⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
