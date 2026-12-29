import CombUnipotent.Symmetric.MarkedLinearQuotient
import CombUnipotent.Symmetric.MarkedUnitaryExistence

/-! # Matrix parameter triples on the two unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature

variable {n : ℕ} {g : GroupLabel} {s : Signs} {w : Fin n → ℤ}

/-- Candidate compactness predicate on the imaginary pairs of single letters. -/
def matchingSigns (x : Marked n) (i j : Fin n) : Prop := x.plus i = x.plus j

structure SheetParameter (g : GroupLabel) (w : Fin n → ℤ) where
  x : Marked n
  B : Basis (Fin n) ℂ (V g)
  frame : x.UnitaryFrame (signatureSpace g) B
  marks : frame.signed = x
  order : S n
  family : x.unitaryParameters g.1 order x.matchingSigns (arrange order w)

def SheetParameter.ordinary (P : SheetParameter (false, s) w) :
    P.x.Ordinary true (P.x.baseWeight true P.x.matchingSigns w P.order) := P.family

def SheetParameter.genuine (P : SheetParameter (true, s) w) :
    P.x.Genuine (P.x.baseWeight true P.x.matchingSigns w P.order) := P.family

def SheetParameter.characters (P : SheetParameter g w) (ν : Fin n → ℤ) :
    Sheet.Lines P.B →* ℂ := by
  rcases g with ⟨_|_, s⟩
  · exact (P.ordinary.atWeight (arrange P.order ν)).comp
      (P.frame.plainEquiv rfl).symm.toMonoidHom
  · exact (P.genuine.atWeight (arrange P.order ν)).comp P.frame.coverEquiv.symm.toMonoidHom

def SheetParameter.triple (P : SheetParameter g w) : Triple n (Sheet.linear g) :=
  ⟨P.B, P.order, P.characters⟩

def SheetParameter.tag (P : SheetParameter g w) : Marked n := P.order • P.x

theorem SheetParameter.plain_character (P : SheetParameter (false, s) w)
    (ν : Fin n → ℤ) (z : P.x.torus true) :
    P.triple.χ ν (P.frame.plainEquiv rfl z) = P.ordinary.atWeight (arrange P.order ν) z := by
  change P.ordinary.atWeight (arrange P.order ν)
    ((P.frame.plainEquiv rfl).symm (P.frame.plainEquiv rfl z)) = _
  rw [MulEquiv.symm_apply_apply]

theorem SheetParameter.cover_character (P : SheetParameter (true, s) w)
    (ν : Fin n → ℤ) (z : P.x.detCover) :
    P.triple.χ ν (P.frame.coverEquiv z) = P.genuine.atWeight (arrange P.order ν) z := by
  change P.genuine.atWeight (arrange P.order ν)
    (P.frame.coverEquiv.symm (P.frame.coverEquiv z)) = _
  rw [MulEquiv.symm_apply_apply]

theorem matchingSigns_move {x y : Marked n} {σ : S n} (h : σ • x = y) (a : S n) :
    x.SameCompact true a σ x.matchingSigns y.matchingSigns := by
  intro i j _
  have he := ((x.move_iff y σ).mp h).2
  rw [matchingSigns, matchingSigns, he, he]

end BMSZ.Counting.Symmetric.Marked
