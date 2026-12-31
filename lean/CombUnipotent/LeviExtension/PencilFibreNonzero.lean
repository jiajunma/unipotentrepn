import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The signature equation excludes an empty unmarking -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    {D : ILS}

/-- The signature equation excludes an empty unmarking. -/
theorem pencil_fibre_nonzero {D : ILS} (hs : SYD.value D.unmark 0 = (1, 1)) : 0 < D.unmark.length := by
  by_contra h
  have hle : D.unmark.length ≤ 0 := not_lt.mp h
  have hlen : D.unmark.length = 0 := Nat.le_zero.mp hle
  have hnil : D.unmark = [] := List.length_eq_zero_iff.mp hlen
  rw [hnil] at hs
  simp [SYD.value] at hs

end BMSZ.Theory.LeviExtension.Effective
