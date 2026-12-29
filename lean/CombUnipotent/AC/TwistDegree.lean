import CombUnipotent.AC.SkewAction
import CombUnipotent.AC.ShiftSymbols

/-! # The full isometry action preserves the PBW filtration -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen.InductionStep

variable [FiniteDimensional ℂ V]

variable (g : Q.isometryGroup)

theorem twist_first {u : algebra Q} (hu : u ∈ (pbw Q).V) :
    twist g u ∈ (pbw Q).V := by
  obtain ⟨c,x,rfl⟩ := word hu
  rw [map_add,map_smul,map_one,twist_gen]
  exact (pbw Q).V.add_mem
    ((pbw Q).V.smul_mem _ ((pbw Q).unit (Submodule.mem_one.mpr ⟨1,map_one _⟩)))
    ((AV.enveloping (matrixLie Q)).gen (adjoint g x)).prop

def first : Module.End ℂ (pbw Q).V :=
  ((twist g).toLinearEquiv.toLinearMap.comp (pbw Q).V.subtype).codRestrict
    (pbw Q).V fun u ↦ twist_first g u.prop

theorem first_gen (x : matrixLie Q) :
    first g ((AV.enveloping (matrixLie Q)).gen x) =
      (AV.enveloping (matrixLie Q)).gen (adjoint g x) :=
  Subtype.ext (twist_gen g x)

theorem filtered (n : ℕ) {u : algebra Q} (hu : u ∈ (pbw Q).V ^ n) :
    twist g u ∈ (pbw Q).V ^ n := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero] at hu ⊢
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hu
    exact Submodule.mem_one.mpr ⟨c,((twist g).commutes c).symm⟩
  | succ n ih =>
    rw [pow_succ'] at hu ⊢
    refine Submodule.mul_induction_on
      (C := fun w ↦ twist g w ∈ (pbw Q).V * (pbw Q).V ^ n) hu ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul (twist_first g ha) (ih hb)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem degree_zero :
    Shift (filtration (pbw Q)) (filtration (pbw Q)) 0 (twist g).toLinearEquiv.toLinearMap := by
  intro n y hy
  rw [zero_add]
  cases n with
  | zero =>
    rw [(filtration _).start,Submodule.mem_bot] at hy
    rw [hy,map_zero]
    exact Submodule.zero_mem _
  | succ n => exact filtered g n hy

end BMSZ.AC.Isometry
