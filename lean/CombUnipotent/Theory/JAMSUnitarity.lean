import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Unitary.Whittaker

/-!
# Construction and Unitarity, Theorem 2.1

This is the statement to prove, with the quantifiers of Table 2.1 and (2.2).
The reduction by real form below does not prove any of the three component claims.
-/

noncomputable section

namespace BMSZ.Theory.Paper

open UnitaryLift Analysis.RootDensity Analysis.SectionTen.InductionStep.ClassicalGroup
open Orbit

/-- JAMS, p. 6. Each special unipotent action on one of the ten real groups is
unitarizable. A partition is tested in the dual group of the chosen real form. -/
def Theorem21 : Prop :=
  ∀ (xs : DualPart) {G : Type} [Group G] (X : Action G), JAMS.Special xs X → Unitarizable X

namespace JAMS

/-- The real and quaternionic general linear cases of Table 2.1. -/
def LinearStatement : Prop :=
  (∀ (n : ℕ) (xs : DualPart) (X : Action (RealGL n)), SpecialA realMatrix xs X → Unitarizable X) ∧
  (∀ (n : ℕ) (xs : DualPart) (X : Action (QuaternionGL n)),
    SpecialA quaternionMatrix xs X → Unitarizable X)

/-- Both unitary groups on every signature, including the determinant cover. -/
def UnitaryStatement : Prop :=
  ∀ (cv : Bool) (z : Signs) (xs : DualPart) (X : Action (Unitary cv z)),
    SpecialUnitary cv z xs X → Unitarizable X

/-- All six orthogonal and symplectic rows, without a good-parity condition. -/
def ClassicalStatement : Prop :=
  ∀ (s : Signature) (xs : DualPart) (X : Action (standardGroup s).G),
    SpecialClassical s xs X → Unitarizable X

/-- The statement splits by the actual real group. Each implication keeps the
original action. In particular there is no surjectivity assumption on a packet atlas. -/
theorem by_family : Theorem21 ↔ LinearStatement ∧ UnitaryStatement ∧ ClassicalStatement := by
  constructor
  · intro h
    exact ⟨⟨fun _ xs X hx ↦ h xs X (.real hx), fun _ xs X hx ↦ h xs X (.quaternion hx)⟩,
      fun _ _ xs X hx ↦ h xs X (.unitary hx), fun _ xs X hx ↦ h xs X (.classical hx)⟩
  · rintro ⟨hl, hu, hc⟩ xs G inst X h
    cases h with
    | real hx => exact hl.1 _ xs _ hx
    | quaternion hx => exact hl.2 _ xs _ hx
    | unitary hx => exact hu _ _ xs _ hx
    | classical hx => exact hc _ xs _ hx

/-- The conclusion on a special action is a continuous, positive definite,
invariant Hermitian form on its own space of smooth vectors. -/
theorem form_iff : Theorem21 ↔
    ∀ (xs : DualPart) {G : Type} [Group G] (X : Action G), Special xs X →
      ∃ Q : Hermitian X.V, Continuous (fun p : X.V × X.V ↦ Q.B p.1 p.2) ∧
        Q.Definite 1 ⊤ ∧ ∀ g x y, Q.B (X.act g x) (X.act g y) = Q.B x y :=
  Iff.rfl

end JAMS
end BMSZ.Theory.Paper
