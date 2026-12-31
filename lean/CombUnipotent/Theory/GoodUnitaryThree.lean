import CombUnipotent.Theory.GoodUnitaryOpposition
import CombUnipotent.Unitary.PrintedRank
import CombUnipotent.Unitary.Rectangles

/-! # The three-box correction inside the U(2,1) packet -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open TypeA TypeA.Induction UnitaryFock UnitaryLift

variable {C : Data} (H : C.Inputs)

include H

/-- The intermediate class at the double cover of U(1,1) is not self-dual.
The sign in its single row of length two is reversed by the smooth dual. -/
theorem middle_dual :
    let t := painting.descend
    C.M.dual t.group (C.M.run true t) ≠ C.M.run true t := by
  apply dual_ne H (C.run H painting.descend)
  rw [PUP.descend_eq,UnitaryFock.signed]
  decide +kernel

/-- The printed case also vanishes using only the signed path obstruction
and the general tower inputs. -/
theorem printed_zero :
    Subsingleton (C.M.rep (false,(2,1)) (C.M.run false painting)).V := by
  rw [← groups.1,← not_nontrivial_iff_subsingleton]
  intro hn
  obtain ⟨F,hf,_⟩ := (C.printed_live H painting hn).orbit
  exact dot_dot_r.2 ⟨F,hf⟩

theorem printed_excluded (x : C.Packet (false,(2,1)) rows) :
    x.val ≠ C.M.run false painting := by
  intro he
  have hn := x.prop.1.2.1
  rw [he] at hn
  exact (not_nontrivial_iff_subsingleton.mpr (printed_zero H)) hn

theorem corrected_three :
    (∃ y : C.Packet (false,(2,1)) rows, y.val = C.M.run true painting) ∧
      Unitarizable (C.M.rep (false,(2,1)) (C.M.run true painting)) ∧
      Single (C.cycle (false,(2,1)) rows (C.M.run true painting)) signs := by
  have p := C.run H painting
  have h := And.intro p.in_packet (And.intro p.unitary p.top)
  rw [groups.1,show painting.shape.colLens = rows from columns,UnitaryFock.signed] at h
  exact h

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)] {P : A.Unitary sorted false (2,1)}
  (hP : A.Problem.unitary P ∈ D.typeA) (same : P.model.U = C.Packet (false,(2,1)) rows)

include hP same

theorem three_box_packet :
    Nonempty (C.Packet (false,(2,1)) rows) ∧
      ∀ x : C.Packet (false,(2,1)) rows,
        x.val = C.M.run true painting ∧ x.val ≠ C.M.run false painting ∧
          Unitarizable (C.M.rep (false,(2,1)) x.val) := by
  have count : Nat.card (C.Packet (false,(2,1)) rows) = 1 := by
    rw [← same,A.Unitary.count_eq hP,UnitaryFock.count]
  have hs := (Nat.card_eq_one_iff_unique.mp count).1
  obtain ⟨⟨y,hy⟩,hu,_⟩ := corrected_three H
  refine ⟨⟨y⟩,fun x ↦ ?_⟩
  have he : x.val = C.M.run true painting := (congrArg Subtype.val (hs.elim x y)).trans hy
  exact ⟨he,printed_excluded H x,by rw [he]; exact hu⟩

end BMSZ.Theory.GoodUnitary
