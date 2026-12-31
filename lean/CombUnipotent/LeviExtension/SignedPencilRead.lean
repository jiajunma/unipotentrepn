import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Reading a pure tensor gives the expected algebra-map scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ S R : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → S) (F : E → V) (T : V)
    (D : S ⊗[ℂ] V) (u : S →ₐ[ℂ] R)

/-- Reading a pure tensor gives the expected algebra-map scalar. -/
theorem signed_pencil_read {V : Type} {R : Type} [AddCommGroup V] [Module ℂ V] [CommRing R] [Algebra ℂ R] (T : V) (l : Dual ℂ V) : read l ((1 : R) ⊗ₜ[ℂ] T) = algebraMap ℂ R (l T) := by
  rw [read_pure, Algebra.smul_def, mul_one]

end BMSZ.Theory.LeviExtension.Effective
