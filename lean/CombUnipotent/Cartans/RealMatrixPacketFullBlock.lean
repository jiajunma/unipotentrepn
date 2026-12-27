import CombUnipotent.Cartans.RealMatrixPacketWallEvaluation
import CombUnipotent.Cartans.RealParameterFullBlock

/-! # The evaluation on the selected irreducibles from the full block -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

namespace Rows
variable {P} (D : P.Rows)

/-- A full coefficient block. The geometric condition only concerns
nonzero irreducible values. -/
structure Block where
  ν : D.highest.L
  full : Wall.FullBlock D.chart D.b ν
  target : P.U ↪ full.irr
  square (x : P.cut.V) : D.chart.level ν (D.selected.inc x) =
    Wall.includeBasis (Pi.basisFun ℂ P.U) full.simple target (P.ev x)
  variety (i : Σ z, (D.data z).I) (u : full.irr) :
    D.chart.level ν (D.b i) = full.simple u →
      (P.allowed (D.highest.label i) ↔ u ∈ Set.range target)

namespace Block
variable {D} (B : D.Block)

def inc := Wall.includeBasis (Pi.basisFun ℂ P.U) B.full.simple B.target

theorem inj : Function.Injective B.inc := Wall.includeBasis_injective _

theorem basis (i : D.index) : D.chart.level B.ν (D.b (D.toFull i)) =
    B.inc (P.ev (D.selected.basis i)) :=
  (congrArg (D.chart.level B.ν) (D.selected.basis_apply i).symm).trans (B.square _)

theorem keep {i : Σ z, (D.data z).I} {u : B.full.irr}
    (he : D.chart.level B.ν (D.b i) = B.full.simple u) :
    i ∈ Set.range D.toFull ↔ u ∈ Set.range B.target := by
  rw [← B.variety i u he,D.label]
  exact Wall.kept_iff P.passes i

include B in
theorem hit (u : P.U) : ∃ i, P.ev (D.selected.basis i) = Pi.basisFun ℂ P.U u := by
  obtain ⟨i,hi⟩ := B.full.hit (B.target u)
  obtain ⟨j,rfl⟩ := (B.keep hi).mpr ⟨u,rfl⟩
  refine ⟨j,B.inj ?_⟩
  rw [← B.basis,hi,inc,Wall.includeBasis_apply]

include B in
theorem onto : Function.Surjective P.ev := by
  apply LinearMap.range_eq_top.mp
  rw [← top_le_iff,← (Pi.basisFun ℂ P.U).span_eq,Submodule.span_le]
  rintro _ ⟨u,rfl⟩
  obtain ⟨i,hi⟩ := B.hit u
  exact ⟨_,hi⟩

theorem simple (i : D.index) (h : D.chart.value B.ν (D.b (D.toFull i)) ≠ 0) :
    ∃ u, D.chart.value B.ν (D.b (D.toFull i)) = (B.inc (Pi.basisFun ℂ P.U u)).val := by
  obtain ⟨u,hu⟩ := B.full.value _ h
  obtain ⟨v,rfl⟩ := (B.keep hu).mp ⟨i,rfl⟩
  exact ⟨v,congrArg Subtype.val (hu.trans (Wall.includeBasis_apply B.target v).symm)⟩

end Block
end Rows

end BMSZ.Theory.Packet
