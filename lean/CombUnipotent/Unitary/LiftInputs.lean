import CombUnipotent.Unitary.LiftData
import CombUnipotent.Unitary.OrbitBound

/-! # Precise one-step classical inputs for the proof of the unitary recursion -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Data
variable (D : Data)

/-- At the zero-dimensional group these facts concern the trivial line
or the genuine line. The top cycle consists of the zero orbit. -/
structure Origin : Prop where
  member : ∀ b, D.M.seed b ∈ D.cw (b,(0,0))
  parameter : ∀ b, D.Bound (b,(0,0)) [] (D.M.seed b)
  rank : ∀ b, AtMost (D.cycle (b,(0,0)) [] (D.M.seed b)) []
  trivialTest : ∀ b, D.ModelAt (b,(0,0)) (D.M.seed b) 0 true

/-- The length, primitive ideal and associated cycle results used by
the construction in §12.2. -/
structure PrimitiveInput : Prop where
  series : ∀ g x, x ∈ D.cw g → Series (D.M.rep g) (D.cw g) x
  top : ∀ t : PUP, TopTheory (D.M.rep t.group) (D.cw t.group)
    (D.Bound t.group t.shape.colLens) (D.cycle t.group t.shape.colLens)
  primitive : ∀ (t : PUP) x, D.Simple t.group x → D.Bound t.group t.shape.colLens x →
    D.annihilated t.group t.shape.colLens x
/-- The independent good-parity theorem cited on p. 90 of Construction.
It is available without registering a system of theta lifts. -/
def StandardUnitarity : Prop :=
  ∀ (t : PUP) (x : D.Packet t.group t.shape.colLens),
    Unitarizable (D.M.rep t.group x.val)

structure Classical : Prop extends PrimitiveInput D where
  goodUnitary : D.StandardUnitarity

/-- Contragredients, conjugate Heisenberg models and the transpose
action on ranks of associated characters. -/
structure Duality : Prop where
  admissible : ∀ g x, D.Simple g x → D.Simple g (D.M.dual g x)
  central : ∀ g x, D.Simple g x → ∀ μ, D.central g μ x →
    D.central g (μ.map Neg.neg) (D.M.dual g x)
  conjugate : ∀ g x, D.Simple g x → Unitarizable (D.M.rep g x) →
    Nonempty (Conjugates (D.M.rep g x) (D.M.rep g (D.M.dual g x)))
  signs : ∀ (t : PUP) (N : D.A.Mat t),
    Nonempty (Conjugates ((D.test t.group N.op).osc true) ((D.test t.group N.op).osc false))
  transpose : ∀ (t : PUP) x, D.Simple t.group x → D.bounded t.group t.shape.colLens x →
    D.bounded t.group t.shape.colLens (D.M.dual t.group x) ∧
      ∀ F, D.cycle t.group t.shape.colLens (D.M.dual t.group x) (oppose F) =
        D.cycle t.group t.shape.colLens x F

/-- Howe finiteness, transfer of infinitesimal characters, the upper
bound on associated characters, and Gómez–Zhu for a full rank Hom map.
The variable y is always the representation actually tensored in
the coinvariants. The isotypic quotient in the Hom model uses its
contragredient. The two choices of b name the same signed test by
replacing N with its negative. -/
structure Theta : Prop where
  finite : ∀ (t : PUP), t.shape.colLens ≠ [] → ∀ y, D.Simple t.descend.group y →
    D.M.Full t.group t.descend.group y →
    D.M.lift t.group t.descend.group y ∈ D.cw t.group
  character : ∀ (t : PUP), t.shape.colLens ≠ [] → ∀ y, D.Simple t.descend.group y →
    D.M.Full t.group t.descend.group y → ∀ μ, D.central t.descend.group μ y →
    D.central t.group (row (t.shape.card - t.descend.shape.card) + μ.map Neg.neg)
      (D.M.lift t.group t.descend.group y)
  upper : ∀ (t : PUP), t.shape.colLens ≠ [] → ∀ y, D.Simple t.descend.group y →
    D.M.Full t.group t.descend.group y → D.bounded t.descend.group t.descend.shape.colLens y →
    let x := D.M.lift t.group t.descend.group y
    D.bounded t.group t.shape.colLens x ∧
      Compact.Estimate t (D.cycle t.group t.shape.colLens x)
        (D.cycle t.descend.group t.descend.shape.colLens y)
  whittaker : ∀ (t : PUP), t.shape.colLens ≠ [] → ∀ y, D.Simple t.descend.group y →
    D.M.Full t.group t.descend.group y →
    ∀ (T : D.A.Mat t) (N : D.A.Mat t.descend) (b : Bool),
    HomModel.Maximal (D.A.space t) (D.A.space t.descend) T.op (if b then -N.op else N.op) →
    Nonempty (((D.test t.descend.group N.op).space (D.M.rep t.descend.group y) b) ≃ₗ[ℂ]
      ((D.test t.group T.op).space (D.M.rep t.group (D.M.lift t.group t.descend.group y)) true))

structure Inputs : Prop where
  completions : D.M.Completions
  origin : D.Origin
  classical : D.Classical
  duality : D.Duality
  theta : D.Theta

end Data

end BMSZ.Theory.UnitaryLift
