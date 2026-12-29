import CombUnipotent.Symmetric.MarkedMatchDelta
import CombUnipotent.Symmetric.MarkedRootCorrection
import CombUnipotent.Symmetric.MarkedTorusDifferential

/-! # The weight test for characters pulled back along a line group equivalence -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Det

theorem pullback_lift_differential_iff {n : ℕ} {x : Marked n} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (B : Basis (Fin n) ℂ V) {G : Type*} [Group G] (e : x.detCover ≃* G) (χ : G →* ℂ)
    (k : Fin n → ℤ) (d : Dual ℂ (diagonalLie B)) (hd : d = weight B (fun i ↦ (k i : ℂ) / 2)) :
    HasCartanDifferential B (fun v : x.motions true ↦ e (Det.up v)) χ d ↔ HasLiftWeight (χ.comp e.toMonoidHom) k := by
  rw [hd]
  exact differential_lift_weight_iff B (χ.comp e.toMonoidHom) k

end BMSZ.Counting.Symmetric.Marked.Cartan
