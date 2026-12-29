import CombUnipotent.AC.Generation
import CombUnipotent.AC.Rows

/-! # Discharging the combinatorial premise for both classical groups -/

noncomputable section
namespace BMSZ.AC.Rows

/-- Use the specializations proved in `Rows.degenerations` for the five
changes of rows. The choice of sign is made from the space itself. -/
theorem closure_of_degenerations {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {P : ClassicalSpace V} {xs : DualPart}
    (hd : ∀ o, Degenerations P o) : ClosureOrder P xs := by
  rcases P.ε_cases with h | h
  · exact of_steps (generation true _) (hd true) h
  · exact of_steps (generation false _) (hd false) h

end BMSZ.AC.Rows
