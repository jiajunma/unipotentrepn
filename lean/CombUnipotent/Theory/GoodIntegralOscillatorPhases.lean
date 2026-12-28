import CombUnipotent.Analysis.IntegralFockBlockDiagram

/-! # The compact scalar input is equivalent to normalization for all three oscillators -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.Symplectic.Two

namespace OscillatorChoice

variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}

theorem phases (h : ClassicalGroup.Block.StandardDiagram d) : d.Phases :=
  ⟨h.middle,h.source,h.target,h.large,.ofData h.first,.ofData h.last,.ofData h.ambient⟩

theorem standard (h : d.Phases) : ClassicalGroup.Block.StandardDiagram d :=
  ⟨h.middle,h.source,h.target,h.large,h.first.data h.middle.standard h.source.standard,
    h.second.data h.target.standard h.middle.standard,
    h.ambient.data h.large.standard h.middle.standard⟩

theorem phases_iff : d.Phases ↔ ClassicalGroup.Block.StandardDiagram d := ⟨standard,phases⟩

theorem phases_normalization (h : ClassicalGroup.Block.StandardDiagram d) :
    d.normalization (phases h) = h.normalization := rfl

theorem normalized_iff
    (s : S.CoverData) (a : A.CoverData) (u : U.CoverData) (r : R.CoverData) :
    d.Phases ↔ Normalized d.first s.standard.line a.standard.line ∧
      Normalized d.second u.standard.line s.standard.line ∧
      Normalized d.ambient r.standard.line s.standard.line :=
  phases_iff.trans (ClassicalGroup.Block.standard_iff s a u r)

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
