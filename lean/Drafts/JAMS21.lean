import CombUnipotent.Theory.JAMSUnitarity

/-!
# Unfinished proof of JAMS Theorem 2.1

This file is outside the verified library. All four theorems below are unfinished.
The three missing proofs have separate issues. The verified statement and reduction
live in `CombUnipotent.Theory.JAMSUnitarity`. See #19 and #313 for the model comparisons.
-/

namespace BMSZ.Theory.Paper.JAMS

open Orbit

/-- Unfinished, #320. Both general linear groups, including empty packets. -/
theorem linear_unitarity : LinearStatement := by
  sorry

/-- Unfinished, #321. The unitary group and its determinant cover. -/
theorem unitary_unitarity : UnitaryStatement := by
  sorry

/-- Unfinished, #322. All six orthogonal and symplectic groups, in both parities. -/
theorem classical_unitarity : ClassicalStatement := by
  sorry

/-- Unfinished, #19. The assertion on the original action from (2.2). -/
theorem theorem_2_1 (xs : DualPart) {G : Type} [Group G] (X : Action G) (h : Special xs X) :
    ∃ Q : Hermitian X.V, Continuous (fun p : X.V × X.V ↦ Q.B p.1 p.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ g x y, Q.B (X.act g x) (X.act g y) = Q.B x y :=
  by_family.mpr ⟨linear_unitarity, unitary_unitarity, classical_unitarity⟩ xs X h

example : Theorem21 := @theorem_2_1

end BMSZ.Theory.Paper.JAMS
