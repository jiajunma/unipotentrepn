import CombUnipotent.Analysis.NativeRallisFixed

/-! # The signature and split identities for every test row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

namespace Fixed
variable (Z : Fixed s xs q A U R)

def index : Cases s xs :=
  Classical.choice (Finset.nonempty_coe_sort.mpr (exists_test (allowed Z.aux)))

def group (i : Cases s xs) := standardGroup (sig Z.aux i)

theorem signature (i : Cases s xs) : (Z.group i).sig = sig Z.aux i := standardGroup_sig _

theorem kind (i : Cases s xs) : (Z.group i).sig.kind = s := by rw [Z.signature]; rfl

theorem size (i : Cases s xs) : (Z.group i).sig.dim = xs.sum := by
  rw [Z.signature]; exact (row Z.aux _).2

include Z in
theorem left : U.sig.p = A.sig.p + kappa s xs.sum (q.1+q.2) := by
  have h := congrArg Prod.fst Z.final
  simpa only [finalSig,eqPair,Prod.fst_add,← Z.source] using h

include Z in
theorem right : U.sig.q = A.sig.q + kappa s xs.sum (q.1+q.2) := by
  have h := congrArg Prod.snd Z.final
  simpa only [finalSig,eqPair,Prod.snd_add,← Z.source] using h

theorem split (i : Cases s xs) :
    Split (Z.group i).sig A.sig U.sig (kappa s xs.sum (q.1+q.2)) := by
  refine ⟨by rw [Z.size]; exact Z.aux.size,by rw [Z.kind,Z.src],by rw [Z.kind,Z.tgt],
    Z.left,Z.right,?_⟩
  rw [Z.rank]
  simp only [half,Z.kind,Z.size]
  cases s <;> rfl

theorem appears (i : Cases s xs) :
    Appears (Z.group i).sig A.sig U.sig xs.sum (kappa s xs.sum (q.1+q.2)) :=
  .inl ⟨Z.split i,Z.size i⟩

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
