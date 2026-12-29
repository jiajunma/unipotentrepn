import CombUnipotent.Construction.SpecialDescent
import CombUnipotent.CountingProof.Standalone

/-!
# Direct comparison of JAMS pp. 15 and 19 with JEMS p. 94

The input condition below is expressed solely by the column lengths
of (3.7), with zero for missing rows. In the two guards the balanced
pair is expressed in the original row numbers. No marking or choice
of a swapped shape occurs in the comparison.
-/

namespace BMSZ.Construction.SpecialDescent
open DualPart

variable {dp : DualPart} {τ : PBP}

def columns37 (dp : DualPart) (τ : PBP) : Prop :=
  τ.γ = .D ∧ ∀ j : ℕ,
    τ.P.shape.colLen j = (row dp (2*j+1) + 1) / 2 ∧
    τ.Q.shape.colLen j = (row dp (2*j+2) - 1) / 2

theorem columns_iff :
    columns37 dp τ ↔ τ.γ = .D ∧ τ.P.shape = (shapes dp .D ∅).1 ∧
      τ.Q.shape = (shapes dp .D ∅).2 := by
  constructor
  · rintro ⟨hd,hh⟩
    refine ⟨hd,?_,?_⟩
    · ext ⟨i,j⟩
      rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.mem_iff_lt_colLen,(hh j).1,(endpoint_columns dp j).1]
    · ext ⟨i,j⟩
      rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.mem_iff_lt_colLen,(hh j).2,(endpoint_columns dp j).2]
  · rintro ⟨hd,hl,hr⟩
    refine ⟨hd,fun j ↦ ?_⟩
    rw [hl,hr]
    exact endpoint_columns dp j

/-- JAMS 3.12 used as the trigger of 3.14. -/
def page19 (dp : DualPart) (τ : PBP) : Prop :=
  let m := τ.P.shape.colLen 1
  let n := τ.P.shape.colLen 0
  (row dp 2 = row dp 3 ∧ 0 < row dp 3) ∧
    τ.P.paint (m-1) 0 = .r ∧ τ.P.paint (m-1) 1 = .c ∧
    (τ.P.paint (n-1) 0 = .r ∨ τ.P.paint (n-1) 0 = .d)

/-- JEMS 10.4(a) restricted to the same two diagrams. -/
def page94 (dp : DualPart) (τ : PBP) : Prop :=
  let m := τ.P.shape.colLen 1
  (row dp 2 = row dp 3 ∧ 0 < row dp 3) ∧ τ.P.paint (m-1) 1 = .c ∧
    ∀ i < τ.P.shape.colLen 0, m-1 ≤ i → τ.P.paint i 0 = .r ∨ τ.P.paint i 0 = .d

theorem printed_test (hg : GoodParity dp .D) (t : Domain dp) :
    page19 dp t.val ↔ t.val.endpointD := by
  simp only [page19,PBP.endpointD,balanced hg t]

theorem original_test (hg : GoodParity dp .D) (t : Domain dp) :
    page94 dp t.val ↔ drclift t.val := by
  rw [historical t]
  simp only [page94,balanced hg t]

/-- Exact discrepancy on the special shapes of the published paper. -/
theorem journal_gap (hg : GoodParity dp .D) :
    (∃ τ, columns37 dp τ ∧ page19 dp τ ∧ ¬page94 dp τ) ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1 := by
  rw [← obstruction hg]
  constructor
  · rintro ⟨τ,h,ha,hb⟩
    let t : Domain dp := ⟨τ,columns_iff.mp h⟩
    exact ⟨t,(printed_test hg t).mp ha,mt (original_test hg t).mpr hb⟩
  · rintro ⟨t,ha,hb⟩
    exact ⟨_,columns_iff.mpr t.property,(printed_test hg t).mpr ha,mt (original_test hg t).mp hb⟩

/-- An independent reading of the three printed conditions, expanded inline. -/
def journalGapSpec {dp : DualPart} (_ : GoodParity dp .D) : Prop :=
  (∃ τ : PBP, (τ.γ = .D ∧ ∀ j : ℕ,
      τ.P.shape.colLen j = (row dp (2*j+1) + 1) / 2 ∧
      τ.Q.shape.colLen j = (row dp (2*j+2) - 1) / 2) ∧
    ((row dp 2 = row dp 3 ∧ 0 < row dp 3) ∧
      τ.P.paint (τ.P.shape.colLen 1 - 1) 0 = .r ∧
      τ.P.paint (τ.P.shape.colLen 1 - 1) 1 = .c ∧
      (τ.P.paint (τ.P.shape.colLen 0 - 1) 0 = .r ∨ τ.P.paint (τ.P.shape.colLen 0 - 1) 0 = .d)) ∧
    ¬((row dp 2 = row dp 3 ∧ 0 < row dp 3) ∧ τ.P.paint (τ.P.shape.colLen 1 - 1) 1 = .c ∧
      ∀ i < τ.P.shape.colLen 0, τ.P.shape.colLen 1 - 1 ≤ i →
        τ.P.paint i 0 = .r ∨ τ.P.paint i 0 = .d)) ↔
  row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1

/-- The count and the collision hold simultaneously. Only the count is
quantified over varying selections. Both witnesses use exactly (3.7). -/
theorem count_with_collision (hg : OrbitInput dp .D)
    (he : row dp 2 = row dp 3) (hp : 0 < row dp 3) (hr : row dp 2 + 4 ≤ row dp 1) :
    (∀ w ∈ selections dp .D, (atSelection dp .D w).length = countPBP dp .D) ∧
    (∃ τ σ, columns37 dp τ ∧ columns37 dp σ ∧ τ ≠ σ ∧
      τ.signature = σ.signature ∧ τ.epsilon = 0 ∧ σ.epsilon = 0 ∧
      τ.EndpointDescent σ.descended ∧ σ.EndpointDescent σ.descended ∧
      τ.descended ≠ σ.descended ∧ τ.endpointTail.count .c = 2) := by
  refine ⟨fun _ hw ↦ countPBP_exact hg hw,?_⟩
  obtain ⟨t,u,hn,rest⟩ := collision hg.parity he hp hr
  exact ⟨t.val,u.val,columns_iff.mpr t.property,columns_iff.mpr u.property,
    fun h ↦ hn (Subtype.ext h),rest⟩

end BMSZ.Construction.SpecialDescent
