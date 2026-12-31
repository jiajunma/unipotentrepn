import CombUnipotent.LeviExtension.PencilBlockInverse
import CombUnipotent.LeviExtension.PencilBlockModel
import CombUnipotent.LeviExtension.PencilBlockRealization
import CombUnipotent.LeviExtension.PencilChainCenter
import CombUnipotent.LeviExtension.PencilChainSkew

/-! # The graded decomposition of a long string in the punctured pencil -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The graded decomposition of a long string in the punctured pencil -/
theorem pencil_string_realization (Q : ClassicalSpace V) (n : ℕ) :
    ∃ W : End ℂ (Fin (n+2) → V), W ∈ (space Q (n+1)).g ∧
      (∀ x, diag Q (n+1) (W x) = -W (diag Q (n+1) x)) ∧
      ∀ z : ℂ, z ≠ 0 →
        ∃ f : ((V × V) × (Fin n → V)) ≃ₗ[ℂ] (Fin (n+2) → V),
          (∀ (a b : V) (w : Fin n → V),
            (shift (n+1) + z ^ 2 • W : End ℂ (Fin (n+2) → V)) (f ((a,b),w)) =
              f ((z • a,(-z) • b),pencilStringResidual n w)) ∧
          ∀ (a b : V) (w : Fin n → V), diag Q (n+1) (f ((a,b),w)) =
            f ((Q.S b,Q.S a), fun j => ((-1:ℂ)^j.val) • Q.S (w j)) := by
  obtain ⟨i, hi, hj⟩ := pencil_chain_center (n := n + 1) (Nat.succ_pos n)
  refine ⟨pencilChainMatrix i, pencil_chain_skew Q i, pencil_chain_sign Q i, ?_⟩
  intro z hz
  let e := slot (Fin.last (n + 1)) (V := V)
  let X := pencilChainDeformation (V := V) i z
  have h : ∀ u, (X ^ (n + 2)) (e u) = z ^ 2 • (X ^ n) (e u) := by
    intro u
    exact pencil_chain_formula i z u hi hj
  refine ⟨LinearEquiv.ofBijective (pencilBlockMatrix X e n z)
    (pencil_block_inverse i z hi hj hz), ?_, ?_⟩
  · intro a b w
    change X (pencilBlockMatrix X e n z ((a, b), w)) = _
    exact pencil_block_realization X e n z h a b w
  · intro a b w
    change diag Q (n + 1) (pencilBlockMatrix X e n z ((a, b), w)) = _
    exact pencil_block_model i z Q a b w

end BMSZ.Theory.LeviExtension.Effective
