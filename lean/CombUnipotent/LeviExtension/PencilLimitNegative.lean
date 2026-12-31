import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Membership is preserved when replacing L by L or its negative -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T L : End ℂ V} (δ : Bool)

/-- Membership is preserved when replacing L by L or its negative. -/
theorem pencil_limit_negative (h : L ∈ Q.p) (B : End ℂ V) (hb : B = L ∨ B = -L) : B ∈ Q.p := by
  rcases hb with hB | hB
  · rw [hB]
    exact h
  · rw [hB]
    exact Q.p.neg_mem h

end BMSZ.Theory.LeviExtension.Effective
