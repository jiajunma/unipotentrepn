import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The two off-diagonal Boolean cases are exactly the two hypotheses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T L : End ℂ V} (δ : Bool)

/-- The two off-diagonal Boolean cases are exactly the two hypotheses. -/
theorem pencil_limit_swap
    (h : ∀ W : End ℂ V, L - (-L) ≠ ⁅W,T⁆ ∧ -L - L ≠ ⁅W,T⁆) :
    ∀ i j : Bool, i ≠ j → ∀ Z : End ℂ V,
      (if i then L else -L) - (if j then L else -L) ≠ ⁅Z,T⁆ := by
  intro i j hij Z
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact (h Z).2
  · exact (h Z).1
  · exact (hij rfl).elim

end BMSZ.Theory.LeviExtension.Effective
