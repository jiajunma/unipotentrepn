import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The zero-length fibre kernel is zero-dimensional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- The zero-length fibre kernel is zero-dimensional. -/
theorem pencil_fibre_ambient {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (Q : ClassicalSpace V) (n : ℕ) (a : ℂ) :
    finrank ℂ (pencilFibreKernel (pencilColumnSign Q 0) (pencilStringResidual (V := V) 0) n a) = 0 := by
  haveI : Subsingleton (Fin 0 → V) :=
    ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
  have hK :
      pencilFibreKernel (pencilColumnSign Q 0) (pencilStringResidual (V := V) 0) n a = ⊥ := by
    apply le_antisymm
    · intro x hx
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · exact bot_le
  rw [hK, finrank_bot]

end BMSZ.Theory.LeviExtension.Effective
