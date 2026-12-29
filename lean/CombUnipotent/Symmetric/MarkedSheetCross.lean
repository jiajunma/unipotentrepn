import CombUnipotent.Symmetric.MarkedSheetCases

/-! # The cross action on ordinary and genuine unitary matrix triples -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.SheetParameter
open BMSZ.Orbit BMSZ.UnitaryFock Roots

variable {n p : ℕ} {g : GroupLabel} {s : Signs} {w : Fin n → ℤ} (hw : Coset p w)

def changeFamily (cv : Bool) (x : Marked n) (a b : S n) :
    x.unitaryParameters cv a x.matchingSigns (arrange a w) →
      x.unitaryParameters cv b x.matchingSigns (arrange b w) := by
  cases cv
  · exact Ordinary.cross (x := x) (u := true) (C := x.matchingSigns) (a := a) hw b
  · exact Genuine.cross (x := x) (C := x.matchingSigns) (a := a) hw b

def cross (k : S n) (P : SheetParameter g w) : SheetParameter g w :=
  { P with
    order := k * P.order
    family := changeFamily hw g.1 P.x P.order (k * P.order) P.family }

theorem cross_order (k : S n) (P : SheetParameter g w) :
    (cross hw k P).triple.order = k * P.triple.order := rfl

theorem plain_cross (k : S n) (P : SheetParameter (false, s) w) (ν : Fin n → ℤ)
    (t : P.triple.H) :
    (cross hw k P).triple.χ ν t = P.triple.χ ν t *
      P.x.latticeChar true
        (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)
        ((P.frame.plainEquiv rfl).symm t) := by
  change (P.ordinary.cross hw (k * P.order)).atWeight
    (arrange (k * P.order) ν) ((P.frame.plainEquiv rfl).symm t) = _
  rw [P.ordinary.cross_formula hw]
  rfl

theorem cover_cross (k : S n) (P : SheetParameter (true, s) w) (ν : Fin n → ℤ)
    (t : P.triple.H) :
    (cross hw k P).triple.χ ν t = P.triple.χ ν t *
      P.x.latticeChar true
        (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)
        (Det.project P.x (P.frame.coverEquiv.symm t)) := by
  change (P.genuine.cross hw (k * P.order)).atWeight
    (arrange (k * P.order) ν) (P.frame.coverEquiv.symm t) = _
  rw [P.genuine.cross_formula hw]
  rfl

theorem cross_tag (k : S n) (P : SheetParameter g w) :
    (cross hw k P).tag = k • P.tag :=
  mul_smul k P.order P.x

theorem cross_conjugate_iff (k : S n) (P Q : SheetParameter g w) :
    (cross hw k P).triple.Conjugate (cross hw k Q).triple ↔ P.triple.Conjugate Q.triple := by
  rw [conjugate_iff, conjugate_iff, cross_tag, cross_tag, (MulAction.injective k).eq_iff]

@[instance_reducible]
def action (g : GroupLabel) : MulAction (S n) (Classes g w) :=
  classAction _ _ conjugate_iff _ (cross_tag hw)

theorem action_mk (k : S n) (P : SheetParameter g w) :
    let := action hw g
    k • (Quotient.mk (conjugacy g w) P) = Quotient.mk _ (cross hw k P) := rfl

theorem equivariant (k : S n) (z : Classes g w) :
    let := action hw g
    (quotientEquiv g hw (k • z)).val = k • (quotientEquiv g hw z).val :=
  classMove_tag _ _ conjugate_iff _ (cross_tag hw) k z

theorem stabilizer (P : SheetParameter g w) :
    let := action hw g
    MulAction.stabilizer (S n) (Quotient.mk (conjugacy g w) P) = P.tag.stab :=
  classStabilizer _ _ conjugate_iff _ (cross_tag hw) (Quotient.mk _ P)

end BMSZ.Counting.Symmetric.Marked.SheetParameter
