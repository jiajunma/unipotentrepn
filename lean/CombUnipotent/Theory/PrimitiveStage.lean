import CombUnipotent.Theory.InductionCut
import CombUnipotent.Theory.PrimitiveAdjoint

/-! # Use a common ambient representative for the annihilator tests of (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual Topology

variable {T : Tower} {C : Charts T} {S : Stage} {a : T.A} {s : Kind} {z : Signs}
    {u : Position C S s z} {X : Smooth S}

namespace Charts

/-- Changing the predicted marked cycle preserves the smooth action. -/
def remark (X : Smooth S) (v : MarkedCycle) : Smooth {S with cycle := v} where
  E := X.E
  π := X.π
  strong := X.strong
  d := X.d
  compat := X.compat

theorem Presents.remark (h : C.Presents X a) (v : MarkedCycle) :
    C.Presents (Charts.remark X v) a := by
  obtain ⟨hs,ha,i,hi⟩ := h
  exact ⟨hs,ha,⟨i.group,i.e,i.comm⟩,hi⟩

theorem special_remark (h : Special X) (v : MarkedCycle) :
    Special (remark X v) :=
  ⟨h.nonzero,h.simple,h.genuine,h.ideal⟩

theorem Belongs.stage (h : C.Belongs S.rows s z a) (u : Position C S s z) :
    ∃ X : Smooth S, C.Presents X a ∧ Special X := by
  obtain ⟨R,Y,hr,hk,hz,hy,hu⟩ := h
  have hw : background R = background S :=
    C.fixed (S := background R) (R := background S) hy.choose u.valid
      hr (hk.trans u.kind.symm) (hz.trans u.sign.symm)
  have hy' : ∃ Y : Smooth (background R), C.Presents Y a ∧ Special Y :=
    ⟨remark Y 0,hy.remark 0,special_remark hu 0⟩
  rw [hw] at hy'
  obtain ⟨Z,hz,hv⟩ := hy'
  exact ⟨remark Z S.cycle,hz.remark _,special_remark hv _⟩

end Charts

end BMSZ.Theory
