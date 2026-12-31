import CombUnipotent.Analysis.NativeRallisComplete
import CombUnipotent.Theory.GoodParabolicSeries
import CombUnipotent.Analysis.IntegralCycleFamilySiegelCharts

/-! # The native Siegel decomposition on a painted row -/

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

/-- The row supplies the support witness and the determinant twists.
The scalar models are the given factors of this very family. -/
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

/-- The native decomposition includes the strict quaternionic case at total size two. -/
theorem rallis :
  (m.problem P).Rallis := by
  exact (ClassicalGroup.RallisRange.decomposition (m.problem P)).1

def Sections (P : m.Z.family.SiegelFactors) (domain : LiftDomain := .all) : Prop :=
  ∀ X : Smooth (L.obj p.tail), W.Admits C L domain p.tail X → P.Charts m.Z X

open ClassicalGroup GoodIntegral.OscillatorChoice.Rallis
open Analysis.StarExact.IntegralTests

/-- The direct sum on the original Fréchet spaces, in every non-residual row. -/
theorem rallis_direct (hs : (L.obj p).sig.kind ≠ .Cstar) :
    ∃ e : (∀ k, m.Z.family.space k) ≃L[ℂ] (∀ j, (P.series j).X),
      ∀ g z, e (piAct m.Z.family.action g z) =
        piAct (fun j a ↦ (P.series j).τ a) g (e z) :=
  RallisRange.direct (m.problem P) (m.rallis P) hs

/-- The closed submodule and the open quotient on the prescribed lower
family, including the size-two quaternionic endpoint. -/
theorem rallis_strict (hc : (L.obj p).sig.kind = .Cstar) :
    RallisRange.Strict (m.problem P) (LowerFamily.Z (m.problem P) hc) :=
  (RallisRange.decomposition (m.problem P)).2 hc

/-- A chart for each natural character gives the series comparison at
this source. No identification of different choices of sections is needed. -/
theorem parabolic_series {X : Smooth (L.obj p.tail)} (h : P.Charts m.Z X) :
    Family.ParabolicSeries m.Z X :=
  P.parabolic m.Z (m.rallis P) h

def chartAt {domain : LiftDomain}
    (h : m.Sections P domain) : GoodParabolic.Chart D W b c p hd domain where
  toBase := m
  comparison X hx := m.parabolic_series P (h X hx)

def chart (h : m.Sections P) : GoodParabolic.Chart D W b c p hd :=
  m.chartAt P h

end GoodParabolic.Base

end BMSZ.Theory
