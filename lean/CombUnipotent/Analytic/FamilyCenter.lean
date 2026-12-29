import CombUnipotent.Analytic.FamilyModel

/-! # The group center of a finite matrix product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_unit_center {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u : (FamilyAlgebra
    n)ˣ) :
    u ∈ Subgroup.center (FamilyAlgebra n)ˣ ↔ ∀ i, familyUnitAt n i u ∈ Subgroup.center (Matrix
      (Fin (n i)) (Fin (n i)) ℂ)ˣ := by
  constructor
  · intro hu i
    apply Subgroup.mem_center_iff.mpr
    intro v
    let V : ∀ j, (Matrix (Fin (n j)) (Fin (n j)) ℂ)ˣ := Pi.mulSingle i v
    have hv : V i = v := by simp [V]
    have hp : familyUnitAt n i (familyUnits n V) = v := by
      apply Units.ext
      change (V i).val = v.val
      rw [hv]
    have h := congrArg (familyUnitAt n i)
      (Subgroup.mem_center_iff.mp hu (familyUnits n V))
    rw [map_mul, map_mul, hp] at h
    exact h
  · intro hu
    apply Subgroup.mem_center_iff.mpr
    intro w
    apply Units.ext
    funext i
    exact congrArg Units.val
      (Subgroup.mem_center_iff.mp (hu i) (familyUnitAt n i w))

end BMSZ.Counting.Analytic
