import CombUnipotent.Cartans.RealMatrixPacketDualCell
import CombUnipotent.Cartans.RealParameterReturnRows

/-! # Nonrepetition on the retained real cells -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

namespace Rows

variable {P} (D : P.Rows)

abbrev index := Wall.kept (P.RealIndex D.data) P.passes
abbrev toFull : D.index ↪ Σ z, (D.data z).I := Wall.keep _ P.passes
abbrev chart := D.highest.comparison.P

/-- Inputs for evaluation at a dominant singular point. The Schmid--Zuckerman
surjectivity and the Vogan alternatives are stated without an injectivity
or nonrepetition hypothesis on the surviving parameters. -/
structure Singular where
  indexEquiv : D.index ≃ P.basis
  ν : D.highest.L
  stabilizer : Wall.Stabilizer D.highest.A P.φ P.simple ν
  regular : Wall.Return D.chart P.φ ν
  embed : (P.U → ℂ) →ₗ[ℂ] D.chart.U
  inj : Function.Injective embed
  square (x : P.cut.V) : D.chart.value ν (D.selected.inc x) = embed (P.ev x)
  onto : Function.Surjective P.ev
  zero (i : D.index) : D.chart.value ν (D.b (D.toFull i)) = 0 →
    ∃ j, P.simple j ∈ Set.range P.φ ∧
      Subsingleton ((D.highest.comparison.walls.walls j).X (D.toFull i)).V
  irreducible (i : D.index) : D.chart.value ν (D.b (D.toFull i)) ≠ 0 →
    ∃ u, D.chart.value ν (D.b (D.toFull i)) = embed (Pi.basisFun ℂ P.U u)

namespace Singular

variable {D} (E : D.Singular)

theorem basis (i : D.index) :
    D.chart.value E.ν (D.b (D.toFull i)) = E.embed (P.ev (D.selected.basis i)) :=
  (congrArg (D.chart.value E.ν) (D.selected.basis_apply i).symm).trans (E.square _)

theorem nonzero {i : D.index} (h : P.ev (D.selected.basis i) ≠ 0) :
    D.chart.value E.ν (D.b (D.toFull i)) ≠ 0 := by
  rw [E.basis]
  exact fun he ↦ h (E.inj (he.trans (map_zero E.embed).symm))

include E in
theorem simple {i : D.index} (h : P.ev (D.selected.basis i) ≠ 0) :
    ∃ u, P.ev (D.selected.basis i) = Pi.basisFun ℂ P.U u := by
  obtain ⟨u,hu⟩ := E.irreducible i (E.nonzero h)
  exact ⟨u,E.inj ((E.basis i).symm.trans hu)⟩

include E in
theorem distinct {i j : D.index} (h : P.ev (D.selected.basis i) ≠ 0)
    (he : P.ev (D.selected.basis i) = P.ev (D.selected.basis j)) : i = j :=
  D.toFull.injective (D.highest.comparison.walls.distinct E.stabilizer E.regular
    (E.nonzero h) (by rw [E.basis,E.basis,he]))

end Singular
end Rows

end BMSZ.Theory.Packet
