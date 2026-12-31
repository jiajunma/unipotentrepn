import CombUnipotent.LeviExtension.PencilStringAmbient
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Commutation and vanishing on the last slot force the endomorphism to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ)

/-- Commutation and vanishing on the last slot force the endomorphism to vanish. -/
theorem pencil_chain_kernel (F : End ℂ (Fin (n + 1) → V))
    (hf : ∀ x : Fin (n + 1) → V, F (pencilChainDeformation i z x) = pencilChainDeformation i z (F x))
    (ht : ∀ v : V, F (slot (Fin.last n) v) = 0) :
    F = (0 : End ℂ (Fin (n + 1) → V)) := by
  have hK : LinearMap.ker F = ⊤ :=
    pencil_string_ambient (i := i) (z := z) (H := LinearMap.ker F)
      (by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hf, hx, map_zero])
      (by
        intro v
        rw [LinearMap.mem_ker]
        exact ht v)
  apply LinearMap.ext
  intro x
  have hx : x ∈ LinearMap.ker F := by
    rw [hK]
    simp
  have hx' : F x = 0 := LinearMap.mem_ker.mp hx
  simpa using hx'

end BMSZ.Theory.LeviExtension.Effective
