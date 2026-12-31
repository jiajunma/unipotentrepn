import CombUnipotent.LeviExtension.PencilBlockIdentity
import CombUnipotent.LeviExtension.PencilChainEquation
import CombUnipotent.LeviExtension.PencilBlockCenter
import CombUnipotent.LeviExtension.PencilBlockMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Apply the pencil block identity with the diagonal string operator and Q.S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {n : ℕ} (i : Fin (n+1)) (z : ℂ) (Q : ClassicalSpace V)

/-- Apply the pencil block identity with the diagonal string operator and Q.S. -/
theorem pencil_block_model (a b : V) (w : Fin n → V) :
    diag Q (n + 1)
        ((pencilBlockMatrix (pencilChainDeformation i z)
          (slot (Fin.last (n + 1)) (V := V)) n z) ((a, b), w)) =
      (pencilBlockMatrix (pencilChainDeformation i z)
        (slot (Fin.last (n + 1)) (V := V)) n z)
        ((Q.S b, Q.S a), fun j => ((-1 : ℂ) ^ j.val) • Q.S (w j)) := by
  have hx : ∀ v, diag Q (n + 1) (pencilChainDeformation i z v) =
      -pencilChainDeformation i z (diag Q (n + 1) v) := by
    intro v
    exact pencil_chain_equation (i := i) (z := z) (Q := Q) v
  have he : ∀ u : V,
      diag Q (n + 1) (slot (Fin.last (n + 1)) (V := V) u) =
        ((-1 : ℂ) ^ (n + 1)) •
          slot (Fin.last (n + 1)) (V := V) (Q.S u) := by
    intro u
    exact pencil_block_center (Q := Q) u
  exact pencil_block_identity
    (pencilChainDeformation i z)
    (slot (Fin.last (n + 1)) (V := V))
    n z (diag Q (n + 1)) Q.S hx he a b w

end BMSZ.Theory.LeviExtension.Effective
