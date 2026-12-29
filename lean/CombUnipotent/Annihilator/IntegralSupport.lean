import CombUnipotent.Annihilator.RootInteger

/-! # Integrality of weights below an integral highest weight
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem sub_integral_lattice {D : LieData} {B : Flag D} (R : B.Roots)
    {δ μ : B.Weight} (hi : δ ∈ R.weightGroup) (h : δ - μ ∈ R.rootLattice) :
  μ ∈ R.weightGroup := by
  intro α hα
  obtain ⟨i, hi'⟩ := hi α hα
  obtain ⟨j, hj'⟩ := R.lattice_integer h α hα
  refine ⟨i - j, ?_⟩
  rw [Int.cast_sub, ← hi', ← hj', LinearMap.sub_apply, sub_sub_cancel]

end BMSZ.Counting.Continuation.AV.Flag.Roots
