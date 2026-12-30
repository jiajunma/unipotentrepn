import CombUnipotent.LeviExtension.AmbientGraphSupport
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Off support, the fibre tensor product is a subsingleton -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P Ω N : Type} [CommRing P] [Field Ω] [Algebra P Ω]
    [AddCommGroup N] [Module P N]

/-- Off support, the fibre tensor product is a subsingleton. -/
theorem ambient_graph_evaluation (p : P) (hp : ∀ n : N, p • n = 0) (hχ : algebraMap P Ω p ≠ 0) :
    finrank Ω (Ω ⊗[P] N) = 0 := by
  haveI : Subsingleton (Ω ⊗[P] N) := ambient_graph_support p hp hχ
  exact finrank_zero_of_subsingleton

end BMSZ.Theory.LeviExtension.Effective
