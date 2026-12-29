import CombUnipotent.Howe.ProjectionDescent
import CombUnipotent.Analysis.NativeRallisFamily
import CombUnipotent.Analysis.IntegralCycleFamilyChoice

/-! # Doubling on the actual preceding group of a painting -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult Module
open RallisRange FamilyBounds

/-- The split group of the Rallis problem, with the parity forced by the target. -/
def bigSignature {s : Kind} {k : ℕ} (a : RallisRange.Allowed s k) : Signature :=
  ⟨(Analysis.Positive.source s).dual,splitRank s k,splitRank s k,by
    have e := a.parity
    cases s <;> simp [Analysis.Positive.source,Kind.dual,splitRank,Valid] at e ⊢ <;> omega⟩

theorem bigSignature_large {s : Kind} {k : ℕ} (a : RallisRange.Allowed s k) :
    Large s k (standardGroup (bigSignature a)).sig := by
  rw [standardGroup_sig]
  exact ⟨rfl,rfl,rfl⟩

/-- The first block stays on the given cover, including the central sign. -/
def rowsOn {s : Kind} {ys : DualPart} {q : Signs} (b : Setup s ys q)
    {A : ClassicalGroup} (d : A.CoverData) (e : A.sig = start b) :
    RallisRange.Rows s ys q A (standardGroup (finish b))
      (standardGroup (bigSignature (allowed b))) :=
  ⟨b,Classical.choice (Block.System.nonempty d (standardGroup_cover (finish b))
    (standardGroup_cover (bigSignature (allowed b)))
    (by rw [e,standardGroup_sig]; exact ambient b (bigSignature_large (allowed b)))),
    e,standardGroup_sig _⟩

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  (h : 2 ≤ (TargetGroup p).sig.dim)

theorem row_start : (SourceGroup p).sig = start (rowProgram p h).setup := by
  have e : (SourceGroup p).sig.kind = (TargetGroup p).sig.kind.dual := by
    rw [source_kind,target_kind]
  have aux {r t : Signature} (hk : r.kind = t.kind)
      (hp : r.p = t.p) (hq : r.q = t.q) : r = t := by
    cases r
    cases t
    congr 1
  exact aux e rfl rfl

abbrev rowRows :=
  rowsOn (rowProgram p h).setup (cover p.kind.dual p.tail.sign) (row_start p h)

abbrev rowCase := picked (rowProgram p h)

theorem case_group : (rowRows p h).group (rowCase p h) = TargetGroup p := by
  apply congrArg standardGroup
  have e : sig (rowRows p h).setup (rowCase p h) = (TargetGroup p).sig := rfl
  exact e.trans (standardGroup_sig _)

theorem case_bit : (rowCase p h).val.2 = p.before :=
  (p.twists (diagram_realizes p rfl) (diagram_realizes p.tail p.dual) h).1

end BMSZ.Theory.Paper.Howe
