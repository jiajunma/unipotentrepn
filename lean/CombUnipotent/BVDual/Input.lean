import CombUnipotent.BVDual.Symbols

/-! # Ordinary and metaplectic duality on a specified enveloping algebra -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module
open scoped Classical

variable {S : Stage}

/-- The column list of the two-stage collapse, with terminal zeros removed. -/
def fullColumns (S : Stage) :=
  (diagram (bvFull S.rows (root S.sig.kind))
    (bvFull_sorted _ (List.sortedGE_iff_pairwise.mpr S.sorted) _)).colLens

/-- Registration specifies the PBW presentation, the action of the
complex isometry group and the Harish-Chandra map of the stage.
The central evaluation is at one half of the neutral element.
There is no ideal or associated-variety conclusion in this datum. -/
structure Datum (S : Stage) where
  pbw : Symbols S
  F : Central.Extension S.R S.Z
  action : F.Action S.space.isometryGroup
  incl : ∀ z, (F.inv z).val = S.center.incl z
  χ : TypeAPacket.Character S.R
  eval : ∀ z, χ (F.inv z) = S.center.character S.rows z

namespace Datum
variable (d : Datum S)

/-- Barbasch--Vogan, as stated in BMSZ, *On the notion of metaplectic
Barbasch--Vogan duality*, Theorem 2.2 and (11). The maximality here
includes the full orthogonal group. -/
def Ordinary : Prop :=
  S.sig.kind ≠ .M → DualOrbit S.rows (root S.sig.kind) →
    ∀ I, Maximal (d.action.Admissible d.χ) I →
      d.pbw.locus I = shapeClosure S.space (fullColumns S)

/-- BMSZ, op. cit., Theorem B and (7). The ideal is maximal over the
full center and the dual algebra is again symplectic. -/
def Metaplectic : Prop :=
  S.sig.kind = .M → DualOrbit S.rows .M →
    ∀ I, IsCoatom I → TypeAPacket.Over d.χ I →
      d.pbw.locus I = shapeClosure S.space (fullColumns S)

end Datum

theorem column_formula (S : Stage) (j : ℕ) :
    (fullColumns S).getD j 0 =
      (match S.sig.kind with
        | .B => collapse true (rowPlus (collapse false S.rows))
        | .C | .Cstar => collapse false (rowMinus (collapse true S.rows))
        | .D | .Dstar => collapse true S.rows
        | .M => collapse false (rowMinus (rowPlus (collapse true S.rows)))).getD j 0 := by
  rw [fullColumns,YoungDiagram.colLens_getD,column_diagram]
  cases S.sig.kind <;> rfl

end BMSZ.Theory.BVDual
