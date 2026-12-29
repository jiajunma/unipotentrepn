/-
Compatibility for sun123zxy, nilpotent-orbit-classical-formalization.
https://github.com/sun123zxy/nilpotent-orbit-classical-formalization
Revision e67911d33af1f99cc17c6c583ff34a138d13c262
NilpotentOrbitClassicalFormalization/YoungDiagramPartition.lean
-/
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push

/-! # Compatibility with the Young diagram equivalence in Mathlib 4.37.1 -/

namespace YoungDiagram

theorem rowLens_ofPartition_eq_parts {n : ℕ} (p : Nat.Partition n) :
    ((ofPartition p).rowLens : Multiset ℕ) = p.parts := by
  rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

end YoungDiagram
