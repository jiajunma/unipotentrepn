import CombUnipotent.LeviExtension.PencilChainSign
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Decompose the deformation into its shift and scaled matrix parts -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- Decompose the deformation into its shift and scaled matrix parts. -/
theorem pencil_chain_equation (x : Fin (n + 1) → V) :
    diag Q n (pencilChainDeformation i z x) = -pencilChainDeformation i z (diag Q n x) := by
  have hadd (u v : Fin (n + 1) → V) :
      diag Q n (u + v) = diag Q n u + diag Q n v := by
    funext k
    simp [diag_eval, map_add, smul_add]
  have hsmul (a : ℂ) (u : Fin (n + 1) → V) :
      diag Q n (a • u) = a • diag Q n u := by
    funext k
    simp [diag_eval, map_smul, smul_smul, mul_comm]
  have hD (u : Fin (n + 1) → V) :
      pencilChainDeformation i z u =
        shift n u + z ^ 2 • pencilChainMatrix i u := by
    simp [pencilChainDeformation]
  calc
    diag Q n (pencilChainDeformation i z x) =
        diag Q n (shift n x + z ^ 2 • pencilChainMatrix i x) := by rw [hD]
    _ = diag Q n (shift n x) +
        diag Q n (z ^ 2 • pencilChainMatrix i x) := hadd _ _
    _ = -shift n (diag Q n x) +
        z ^ 2 • diag Q n (pencilChainMatrix i x) := by
      rw [diag_shift (C := Q) x, hsmul]
    _ = -shift n (diag Q n x) +
        z ^ 2 • (-pencilChainMatrix i (diag Q n x)) := by
      rw [pencil_chain_sign Q i x]
    _ = -(shift n (diag Q n x) +
        z ^ 2 • pencilChainMatrix i (diag Q n x)) := by
      rw [smul_neg]
      abel
    _ = -pencilChainDeformation i z (diag Q n x) := by rw [hD]

end BMSZ.Theory.LeviExtension.Effective
