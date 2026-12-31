import CombUnipotent.LeviExtension.PencilChainSkew
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The pencil deformation lies in the skew submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- The pencil deformation lies in the skew submodule. -/
theorem pencil_chain_ambient (Q : ClassicalSpace V) (i : Fin n) (z : ℂ) :
    pencilChainDeformation i z ∈ (space Q n).g := by
  change shift n + z ^ 2 • pencilChainMatrix i ∈ (space Q n).g
  exact (space Q n).g.add_mem (StringSpace.skew Q n)
    ((space Q n).g.smul_mem (z ^ 2) (pencil_chain_skew Q i))

end BMSZ.Theory.LeviExtension.Effective
