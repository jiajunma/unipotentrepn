import CombUnipotent.Theory.GoodParabolicSeries
import CombUnipotent.Analysis.IntegralCycleFamilySiegelCharts

/-! # Use the registered Siegel comparison on the same painted row -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

namespace GoodParabolic.Base

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

variable (m : Base D W b c p hd) (P : m.Z.family.SiegelFactors)

/-- The comparison is registered once for the entire doubled family.
Both the orbit and the determinant twists are read from this row. -/
def problem : ClassicalGroup.Family.SiegelProblem where
  A := (L.obj p.tail).toClassicalGroup
  U := m.U
  R := m.R
  s := (L.obj p).sig.kind
  xs := (p.program (L.labels p) (L.labels p.tail) hd).orbit
  q := (L.obj p.tail).signs
  family := m.Z.family
  setup := (p.program (L.labels p) (L.labels p.tail) hd).setup
  supported := ⟨_,(p.program (L.labels p) (L.labels p.tail) hd).member⟩
  twist _ := rfl
  factors := P

def Sections (P : m.Z.family.SiegelFactors) (domain : LiftDomain := .all) : Prop :=
  ∀ X : Smooth (L.obj p.tail), W.Admits C L domain p.tail X → P.Charts m.Z X

def chartAt [LocalAssumptions D] (r : m.problem P ∈ D.siegel) {domain : LiftDomain}
    (h : m.Sections P domain) : GoodParabolic.Chart D W b c p hd domain where
  toBase := m
  comparison X hx :=
    P.parabolic m.Z (LocalAssumptions.decomposition (m.problem P) r) (h X hx)

def chart [LocalAssumptions D] (r : m.problem P ∈ D.siegel) (h : m.Sections P) :
    GoodParabolic.Chart D W b c p hd :=
  m.chartAt P r h

end GoodParabolic.Base

end BMSZ.Theory
