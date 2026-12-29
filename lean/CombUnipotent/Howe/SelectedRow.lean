import CombUnipotent.Howe.RowSource
import CombUnipotent.Theory.LocalRows
import CombUnipotent.Analysis.IntegralTenSeries

/-! # Open joint duality at the selected step of the induction in JAMS §10 -/

namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Construction
open BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Analysis.Symplectic
open scoped Classical

/-- Use only compact admissibility of the previous series. The selected entry includes
the actual oscillator and does not require the next full lift to be simple. -/
theorem actual_row {S A : Stage} {X : Smooth A} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
    (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
    {t : Theta S X x} {U R : ClassicalGroup}
    (F : A.Family U R S.sig.kind (p.program s u hd).orbit A.signs)
    (he : t.Selected (p.program s u hd) F)
    (ha : ∃ (d : A.toClassicalGroup.CoverData) (ys : DualPart), A.cycles = lines d ys)
    (prev : Series p.tail X) :
  RowFrame.Quotients t := by
  let r := prev.theorem_10_9.1
  obtain ⟨d, ys, h⟩ := ha
  have hv := r.cycle
  rw [h] at hv
  have hc : ClassicalGroup.CompactSource A.toClassicalGroup t.input :=
    compact_twist t.before hv.1 r.complete
  intro hn hs _
  letI := hn
  let P := p.program s u hd
  have eq : F.entry ⟨P.index, P.in_tests⟩ = t.entry := he
  let J : ClassicalGroup.Entry A.toClassicalGroup → Prop :=
    fun e ↦ JointHowe e.B t.input
  change J t.entry
  rw [← eq]
  exact first_joint F ⟨P.index, P.in_tests⟩ rfl hc hs

end BMSZ.Theory.Paper.Howe
