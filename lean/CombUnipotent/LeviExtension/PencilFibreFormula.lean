import CombUnipotent.LeviExtension.PencilFibreZero
import CombUnipotent.LeviExtension.PencilFibreAmbient
import CombUnipotent.LeviExtension.PencilFibreDimension
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The fibre dimension formula holds for every string length -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- The fibre dimension formula holds for every string length. -/
theorem pencil_fibre_formula : finrank ℂ (pencilFibreKernel (pencilColumnSign Q m) (pencilStringResidual (V := V) m) n a) = (if n < m then finrank ℂ (Q.S.eigenspace a) else 0) := by
  cases m with
  | zero =>
      simpa using (pencil_fibre_ambient Q n a)
  | succ k =>
      change finrank ℂ (pencilFibreKernel (diag Q k) (shift k) n a) =
        (if n < k + 1 then finrank ℂ (Q.S.eigenspace a) else 0)
      by_cases hn : n < k + 1
      · rw [if_pos hn]
        exact pencil_fibre_dimension Q k n a (by omega)
      · have hker : pencilFibreKernel (diag Q k) (shift k) n a = ⊥ := by
          apply le_antisymm
          · intro x hx
            have hx' := (pencil_fibre_test (diag Q k) (shift k) n a x).mp hx
            rcases hx'.2.2 with ⟨u, hu⟩
            have hfun : ((shift k) ^ n) u = 0 := by
              funext i
              exact high_zero u n i (by omega)
            have hx0 : x = 0 :=
              calc
                x = ((shift k) ^ n) u := hu.symm
                _ = 0 := hfun
            simpa using hx0
          · exact bot_le
        simp [hker, hn]

end BMSZ.Theory.LeviExtension.Effective
