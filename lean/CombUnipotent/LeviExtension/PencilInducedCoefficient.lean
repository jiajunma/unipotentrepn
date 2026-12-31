import CombUnipotent.LeviExtension.PencilInducedTrace
import CombUnipotent.LeviExtension.PencilInducedTest
import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.PencilLimitNonzero

/-! # A nonzero coefficient yields a forbidden exceptional split -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}
    {m : SYD.Cycle} {p : Signs}

/-- A nonzero coefficient yields a forbidden exceptional split. -/
theorem pencil_induced_coefficient (hY : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hm : SYD.Over ξ.dual (cols Y) p m) (hbad : ¬ (exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1)) : inductionMap ξ.dual (kappa ξ xs.sum j) m (point D.unmark) = 0 := by
  classical
  by_contra hne
  obtain ⟨W, hcols, hperm, hWne, c₀, hc₀, he⟩ :=
    pencil_induced_trace hY hm hne
  have hsplitW := pencil_limit_witness (Y := W) (c := c₀) hperm he
  rw [hcols] at hsplitW
  exact hbad hsplitW

end BMSZ.Theory.LeviExtension.Effective
