import CombUnipotent.LeviExtension.PencilStringImage
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Higher-slot membership propagates one slot to the left -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V))

/-- Higher-slot membership propagates one slot to the left. -/
theorem pencil_string_left (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V))
    (hs : ∀ x ∈ H, pencilChainDeformation i z x ∈ H) (j : Fin n)
    (ha : ∀ l : Fin (n+1), j.succ ≤ l → ∀ v : V, slot l v ∈ H) :
    ∀ v : V, slot j.castSucc v ∈ H := by
  intro v
  have hself : slot j.succ v ∈ H := ha j.succ le_rfl v
  have hD : pencilChainDeformation i z (slot j.succ v) ∈ H := hs _ hself
  have hstrict : ∀ l : Fin (n+1), j.succ < l → ∀ w : V, slot l w ∈ H :=
    fun l hl w => ha l (le_of_lt hl) w
  have hW : pencilChainMatrix i (slot j.succ v) ∈ H :=
    pencil_string_image i H j.succ hstrict v
  have hp : (z ^ 2 : ℂ) • pencilChainMatrix i (slot j.succ v) ∈ H :=
    H.smul_mem (z ^ 2 : ℂ) hW
  have hshift : shift n (slot j.succ v) ∈ H := by
    have hsub := H.sub_mem hD hp
    simpa [pencilChainDeformation] using hsub
  rw [← StringSpace.lower j v]
  exact hshift

end BMSZ.Theory.LeviExtension.Effective
