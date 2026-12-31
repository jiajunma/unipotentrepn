import CombUnipotent.LeviExtension.PencilChainGrading
import CombUnipotent.LeviExtension.PencilChainMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The pencil chain matrix anti-commutes with diag -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- The pencil chain matrix anti-commutes with diag. -/
theorem pencil_chain_sign {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (Q : ClassicalSpace V) (i : Fin n) : ∀ x : Fin (n+1) → V, diag Q n (pencilChainMatrix i x) = -pencilChainMatrix i (diag Q n x) := by
  intro x
  have hadd (u v : Fin (n + 1) → V) :
      diag Q n (u + v) = diag Q n u + diag Q n v := by
    funext k
    simp only [diag_eval, Pi.add_apply, map_add, smul_add]
  have hsmul (c : ℂ) (u : Fin (n + 1) → V) :
      diag Q n (c • u) = c • diag Q n u := by
    funext k
    simp only [diag_eval, Pi.smul_apply, map_smul]
    rw [smul_comm]
  have h1 := pencil_chain_grading Q i x
  have h2 := pencil_chain_grading Q i.rev x
  simp only [pencilChainMatrix, LinearMap.smul_apply, LinearMap.add_apply]
  rw [hsmul, hadd, h1, h2]
  simp only [smul_add, smul_neg, neg_add]

end BMSZ.Theory.LeviExtension.Effective
