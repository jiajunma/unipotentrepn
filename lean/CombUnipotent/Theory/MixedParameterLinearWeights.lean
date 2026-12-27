import CombUnipotent.Theory.MixedParameterLinearPermutation

/-! # The doubled character before taking the maximal ideal -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
variable {xs : DualPart} {hs : xs.SortedGE}

def sizes (q : Bool) (xs : DualPart) : DualPart :=
  if q then GLUnitary.quaternionBlocks xs else xs

def degree (q : Bool) (d : ℕ) : ℕ := if q then 2*d else d

theorem complex_sizes (q : Bool) (p : A.Paint q (diagram xs hs)) :
    (sizes q xs).map (degree q) = xs := by
  cases q
  · exact List.map_id _
  · have h := (TypeA.even_rows hs).mp ((TypeA.quaternionic_iff _).mp ⟨p⟩)
    change (GLUnitary.quaternionBlocks xs).map (degree true) = _
    rw [GLUnitary.quaternionBlocks_eq p,List.map_map]
    apply (List.map_congr_left ?_).trans (List.map_id _)
    intro i hi
    change 2*(i/2) = i
    have := h i hi
    omega

/-- Twice rho of each actual block in the scalar induction. -/
def weights (q : Bool) (xs : DualPart) : Multiset ℤ :=
  ∑ i : Fin (sizes q xs).length, UnitaryLift.row (degree q ((sizes q xs).get i))

theorem weights_eq (q : Bool) (p : A.Paint q (diagram xs hs)) :
    weights q xs = UnitaryLift.parameter xs := by
  have h := congrArg (fun l : DualPart ↦ (l.map UnitaryLift.row).sum) (complex_sizes q p)
  change (((sizes q xs).map (degree q)).map UnitaryLift.row).sum = (xs.map UnitaryLift.row).sum at h
  rw [GoodUnitary.Fair.parameter_sum,← h,List.map_map]
  rw [weights,← Fin.sum_ofFn]
  have t := List.map_ofFn (f := (sizes q xs).get) (g := UnitaryLift.row ∘ degree q)
  rw [List.ofFn_get] at t
  exact congrArg List.sum t.symm

end Segment

end BMSZ.Theory.MixedParameter
