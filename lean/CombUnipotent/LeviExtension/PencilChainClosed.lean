import CombUnipotent.LeviExtension.PencilChainKernel
import CombUnipotent.LeviExtension.PencilChainFixed
import CombUnipotent.LeviExtension.PencilChainFormula
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Close the difference by shift commutation and the top-slot formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ)

/-- Close the difference by shift commutation and the top-slot formula. -/
theorem pencil_chain_closed (hi : i.val ≤ i.rev.val + 1) (hj : i.rev.val ≤ i.val + 1) :
    (pencilChainDeformation (V := V) i z ^ (n + 1)) =
      z ^ 2 • (pencilChainDeformation (V := V) i z ^ (n - 1)) := by
  let F : End ℂ (Fin (n + 1) → V) :=
    pencilChainDeformation (V := V) i z ^ (n + 1) -
      z ^ 2 • pencilChainDeformation (V := V) i z ^ (n - 1)
  have hcomm : ∀ x : Fin (n + 1) → V,
      F (pencilChainDeformation i z x) =
        pencilChainDeformation i z (F x) := by
    intro x
    have h1 := pencil_chain_fixed (V := V) (i := i) (z := z)
      (m := n + 1) (x := x)
    have h2 := pencil_chain_fixed (V := V) (i := i) (z := z)
      (m := n - 1) (x := x)
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
    rw [h1, h2]
  have ht : ∀ v : V, F (slot (Fin.last n) v) = 0 := by
    intro v
    have hform := pencil_chain_formula (V := V) (i := i) (z := z)
      (hi := hi) (hj := hj) (v := v)
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hform]
    exact sub_self _
  have hF : F = (0 : End ℂ (Fin (n + 1) → V)) :=
    pencil_chain_kernel (V := V) (i := i) (z := z)
      (F := F) (hf := hcomm) (ht := ht)
  exact sub_eq_zero.mp (by simpa only [F] using hF)

end BMSZ.Theory.LeviExtension.Effective
