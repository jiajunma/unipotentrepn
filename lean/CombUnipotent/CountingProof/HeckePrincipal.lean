import CombUnipotent.CountingProof.HeckeRightSupport
import Mathlib.Order.Setoid.Basic

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]
variable [Fintype W] [Fintype L]

/-- Sum of the principal spans at all occurrences of a test representation. -/
def rightSpan (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) : Submodule ℂ (W → ℂ) :=
  ⨆ i : W, ⨆ (_ : cellMultiplicity d i X ≠ 0), principalSpan d i

/-- The actual subspace assigned to a resolution label. -/
def labelSpan (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (l : L) : Submodule ℂ (W → ℂ) :=
  rightSpan d (S.action l)

end BMSZ.Counting.Hecke
