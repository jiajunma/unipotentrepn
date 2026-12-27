import CombUnipotent.Unitary.GradedMoments
import CombUnipotent.Unitary.CompactBound

/-! # Express the rank inequality as a sum over actual compact conjugacy classes -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Compact
open BMSZ.Orbit.SYD
variable {t : PUP}

abbrev space (t : PUP) := Graded.standard t.group.2
abbrev Matrix (t : PUP) := Graded.Matrix (space t) t.shape
abbrev Classes (t : PUP) := Graded.Orbits (space t) t.shape

def name (t : PUP) (u : Classes t) : SYD := (Graded.label u).val.val

theorem names (t : PUP) : Function.Injective (name t) := by
  intro u v he
  exact (Graded.label_bijective _ _).1 (Subtype.ext (Subtype.ext he))

theorem shape (x : Matrix t) : (name t x.orbit).cols = t.shape.colLens :=
  x.label.val.property

theorem signature (x : Matrix t) : (name t x.orbit).sig = t.group.2 :=
  x.label.property.trans (Graded.standard_signature _)

def relates (x : Matrix t) (y : Matrix t.descend) :=
  Graded.Hit (space t) (space t.descend).dual x.op y.op.dualMap

theorem relates_iff (x : Matrix t) (y : Matrix t.descend) :
    relates x y ↔ Graded.Incidence (name t x.orbit) (name t.descend y.orbit) := by
  rw [Graded.incidence_iff]
  apply Graded.compact_iff x.read y.read
  rw [y.label.val.property,← tail_cols,x.label.val.property]
  exact shift_cols t.shape

theorem unique (x : Matrix t) {y z : Matrix t.descend} (hy : relates x y)
    (hz : relates x z) : y.orbit = z.orbit :=
  names _ (((relates_iff x y).mp hy).unique ((relates_iff x z).mp hz))

/-- The estimate for the actual pair of compact groups. The summands
run over classes of matrices satisfying the two moment equations. -/
def Estimate (t : PUP) (u d : SYD → ℕ) : Prop :=
  ∀ F, 0 < u F → ∃ (x : Matrix t) (L : Finset (Classes t.descend)),
    name t x.orbit = F ∧
    (∀ o ∈ L, ∃ y : Matrix t.descend, y.orbit = o ∧ relates x y) ∧
    u F ≤ ∑ o ∈ L, d (name t.descend o)

theorem Estimate.upper {u d : SYD → ℕ} (h : Estimate t u d) : Upper t u d := by
  intro F hf
  obtain ⟨x,L,rfl,hL,hb⟩ := h F hf
  refine ⟨shape x,signature x,L.image (name t.descend),?_,?_⟩
  · intro E he
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,rfl,hy⟩ := hL o ho
    exact (relates_iff x y).mp hy
  · rwa [Finset.sum_image (names _).injOn]

end Compact

end BMSZ.Theory.UnitaryLift
