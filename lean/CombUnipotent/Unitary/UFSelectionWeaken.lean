import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- All old errors increase monotonically in tolerance. -/
theorem rayleigh_joint_weaken (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (E : Finset J) (a : J → ℝ) (i : ℕ) (v : V) (s t : ℝ) (hst : s ≤ t) (hr : (rayleighFamily b T E a) i v s) : (rayleighFamily b T E a) i v t := by
  exact ⟨hr.1.trans hst, fun k hk => (hr.2 k hk).trans hst⟩

end BMSZ.Theory.Paper.JAMS
