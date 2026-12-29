import CombUnipotent.Analysis.NativeRallisFixedReference

/-! # Smaller quaternionic rows over the prescribed block maps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

open OscillatorChoice.Rallis Family Family.SiegelFactors
open StarExact StarExact.IntegralTests QuotientDual Topology
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

namespace Fixed
variable (Z : Fixed s xs q A U R)

variable (hc : s = .Cstar)

abbrev baseLower := LowerFamily.residue Z.family Z.index hc Z.aux.size

/-- Reuse the smaller ambient representations in the auxiliary strict
sequence, with the first and second lifts on the prescribed groups. -/
def lower : Z.family.Residue (Lower xs) where
  H := LowerFamily.group
  l := (Z.baseLower hc).l
  m := (Z.baseLower hc).m
  n := (LowerFamily.Z Z.refProblem hc).n
  d j := reblock ((Z.baseLower hc).d j) ((LowerFamily.Z Z.refProblem hc).d j)
  phase j := reblock_phases _ _ ((Z.baseLower hc).phase j)
    ((LowerFamily.Z Z.refProblem hc).phase j)
  kind := LowerFamily.kind
  size := LowerFamily.size Z.aux.size
  left := (Z.baseLower hc).left
  right := (Z.baseLower hc).right

theorem lower_fixed (j : Lower xs) :
    ((Z.lower hc).H j).sig.p = j.val.1 ∧ ((Z.lower hc).H j).sig.q = j.val.2 ∧
    ((Z.lower hc).d j).j = Z.block.j ∧ ((Z.lower hc).d j).ι = Z.block.ι ∧
    ((Z.lower hc).d j).space = Z.block.space ∧
    ((Z.lower hc).d j).ambient = ((LowerFamily.Z Z.refProblem hc).d j).ambient := by
  have e := LowerFamily.signs j
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e,
    ((Z.lower hc).left j).trans Z.maps.1,((Z.lower hc).right j).trans Z.maps.2,
    (LowerFamily.same_space Z.family Z.index hc Z.aux.size j).trans
      (Z.doubled Z.index).space,rfl⟩

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
