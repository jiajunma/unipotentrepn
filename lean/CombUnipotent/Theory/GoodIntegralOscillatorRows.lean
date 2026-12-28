import CombUnipotent.Theory.GoodIntegralOscillatorPositions

/-! # Building the oscillator row using only the corresponding family diagram -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

attribute [local instance] ClassicalGroup.locally

variable {S A U R : ClassicalGroup}

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable {x : ℕ} {xs : DualPart} {L : Stages} {p : Paint (x :: xs)}
  {hd : 2 ≤ (L.obj p).sig.dim}

/-- The group diagram of a positive-dimensional step, with no
identification of oscillator actions as a field. -/
structure Input (L : Stages) (p : Paint (x :: xs)) (hd : 2 ≤ (L.obj p).sig.dim) where
  U : ClassicalGroup
  R : ClassicalGroup
  Z : FamilyBounds.Weak.Diagrams (L.obj p.tail).toClassicalGroup U R (L.obj p).sig.kind
    (p.program (L.labels p) (L.labels p.tail) hd).orbit (L.obj p.tail).signs
    (picked (p.program (L.labels p) (L.labels p.tail) hd))
  same : Z.S (picked (p.program (L.labels p) (L.labels p.tail) hd)) =
    (L.obj p).toClassicalGroup

def forget {T : Tower} {C : Charts T} {W : Tensors T} {d : GoodTower.Coordinates C L}
    (m : GoodOscillator.Row W d p hd) : Input L p hd :=
  ⟨m.U,m.R,m.Z,m.same⟩

variable [LocalAssumptions D] (r : (models b).Registered D)
  {C : GoodTower.Coordinates ((catalog b).charts r) L}

/-- Every possible marking uses the same oscillator for the two real forms. -/
def row (C : GoodTower.Coordinates ((catalog b).charts r) L) (a : Input L p hd) :
    GoodOscillator.Row ((models b).tensors r.stable) C p hd where
  U := a.U
  R := a.R
  Z := a.Z
  same := a.same
  oscillator := realization b r (C.out p) (C.src p) _ _ a.same

theorem row_eq (m : GoodOscillator.Row ((models b).tensors r.stable) C p hd) :
    row b r C (forget m) = m := rfl

theorem input_eq (a : Input L p hd) :
    forget (row b r C a) = a := rfl

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
