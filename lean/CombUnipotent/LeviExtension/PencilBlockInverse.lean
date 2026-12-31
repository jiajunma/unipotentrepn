import CombUnipotent.LeviExtension.PencilBlockDimension
import CombUnipotent.LeviExtension.PencilBlockAmbient
import CombUnipotent.LeviExtension.PencilBlockMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Surjectivity and the finrank equality give bijectivity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {n : ℕ} (i : Fin (n+1)) (z : ℂ)

/-- Surjectivity and the finrank equality give bijectivity. -/
theorem pencil_block_inverse [FiniteDimensional ℂ V] (hi : i.val ≤ i.rev.val + 1) (hj : i.rev.val ≤ i.val + 1) (hz : z ≠ 0) : Function.Bijective (pencilBlockMatrix (pencilChainDeformation i z) (slot (Fin.last (n+1)) (V := V)) n z) := by
  let M := pencilBlockMatrix (pencilChainDeformation i z)
    (slot (Fin.last (n + 1)) (V := V)) n z
  have hsurj : Function.Surjective M := by
    exact pencil_block_ambient (i := i) (z := z) (hi := hi) (hj := hj) (hz := hz)
  letI : FiniteDimensional ℂ ((V × V) × (Fin n → V)) := by
    infer_instance
  have hdim : Module.finrank ℂ ((V × V) × (Fin n → V)) =
      Module.finrank ℂ (Fin (n + 2) → V) := by
    exact pencil_block_dimension (V := V) (n := n)
  have hinj : Function.Injective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M) hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

end BMSZ.Theory.LeviExtension.Effective
