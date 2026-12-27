import CombUnipotent.Unitary.Infinitesimal
import CombUnipotent.Unitary.CompactBound

/-! # Unitary packet and infinitesimal, cycle and Whittaker data -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap


/-- The objects are representation classes, with an action on a chosen
model for each class. The subset cw consists of genuine Casselman–Wallach
classes for a cover and ordinary ones for a linear group. The test at T
and sign b uses the Whittaker datum at iT for b=true and -iT otherwise. -/
structure Data where
  M : UnitaryFock.System
  A : Family
  cw : GroupLabel → Set M.R
  central : GroupLabel → Multiset ℤ → M.R → Prop
  bounded : GroupLabel → DualPart → M.R → Prop
  annihilated : GroupLabel → DualPart → M.R → Prop
  cycle : GroupLabel → DualPart → M.R → SYD → ℕ
  test : ∀ g : GroupLabel, Module.End ℂ (A.V g.2) → Test (M.G g)

namespace Data
variable (D : Data)

def Simple (g : GroupLabel) (x : D.M.R) := x ∈ D.cw g ∧ (D.M.rep g x).Simple

/-- The ideal is the maximal primitive ideal at the special parameter. -/
def Packet (g : GroupLabel) (xs : DualPart) :=
  {x : D.M.R // D.Simple g x ∧ D.annihilated g xs x}

def Bound (g : GroupLabel) (xs : DualPart) (x : D.M.R) :=
  D.central g (parameter xs) x ∧ D.bounded g xs x

def ModelAt (g : GroupLabel) (x : D.M.R)
    (T : Module.End ℂ (D.A.V g.2)) (b : Bool) :=
  Nontrivial ((D.test g T).space (D.M.rep g x) b)

/-- Inductive invariant for a tower. Neither irreducibility nor a
nonzero model at any positive-dimensional group is an input. -/
structure Result (t : PUP) (x : D.M.R) : Prop where
  simple : D.Simple t.group x
  bound : D.Bound t.group t.shape.colLens x
  ideal : D.annihilated t.group t.shape.colLens x
  unitary : Unitarizable (D.M.rep t.group x)
  top : Single (D.cycle t.group t.shape.colLens x) t.signData
  test : ∀ T : D.A.Mat t, D.A.read T = t.signData → D.ModelAt t.group x T.op true

theorem Result.in_packet {D : Data} {t : PUP} {x : D.M.R} (h : D.Result t x) :
    ∃ y : D.Packet t.group t.shape.colLens, y.val = x :=
  ⟨⟨x,h.simple,h.ideal⟩,rfl⟩

theorem model_nonzero {g : GroupLabel} {x : D.M.R}
    {T : Module.End ℂ (D.A.V g.2)} {b : Bool} (h : D.ModelAt g x T b) :
    Nontrivial (D.M.rep g x).V := (D.test g T).nonzero b h

end Data

end BMSZ.Theory.UnitaryLift
