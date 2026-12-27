import CombUnipotent.CountingProof.QuaternionicPaperInput
import CombUnipotent.Construction.Count

/-!
# Counting cell assignments on the selected shapes

Definition 2.24 uses the same notion of a painting in all six cases.
The signatures below use the actual boxes and the tag of (2.17).
-/

namespace BMSZ.Counting.Cells
open Analysis (Kind)
open DualPart Orbit Pieri

/-- Definition 2.24 with an ordinary label and the two given shapes. -/
abbrev Ordinary (γ : RootType) (P Q : YoungDiagram) :=
  Paper P Q (fun x ↦ x.allowed γ .L) (fun x ↦ x.allowed γ .R)

def forgetTag (γ : RootType) (P Q : YoungDiagram) :
    PBP.PaperSet γ P Q ≃ Ordinary γ P Q where
  toFun t := ⟨t.val.1, t.val.2, t.prop.2.1, t.prop.2.2,
    t.prop.1.left, t.prop.1.right, t.prop.1.sym_P, t.prop.1.sym_Q, t.prop.1.common⟩
  invFun t := ⟨(t.left, t.right),
    ⟨t.validL, t.validR, t.lettersL, t.lettersR, t.dots⟩, t.shapeL, t.shapeR⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ordinary (γ : RootType) (P Q : YoungDiagram) :
    PBPSet γ P Q ≃ Ordinary γ P Q :=
  (PBP.paperEquiv γ P Q).trans (forgetTag γ P Q)

variable {γ : RootType} {P Q : YoungDiagram}

/-- The two ordinary alternatives of (2.17), including the exterior label. -/
def weight (a : Ordinary γ P Q) : Signs :=
  match γ with
  | .Bplus | .Bminus | .D =>
    (a.count .dot + 2 * a.count .r + a.count .c + a.count .d + if γ = .Bplus then 1 else 0,
     a.count .dot + 2 * a.count .s + a.count .c + a.count .d + if γ = .Bminus then 1 else 0)
  | .C | .M =>
    let k := a.left.shape.card + a.right.shape.card
    (k, k)

theorem weight_eq (a : PBPSet γ P Q) :
    weight (ordinary γ P Q a) = a.val.signature := by
  rcases a with ⟨t, rfl, rfl, rfl⟩
  rcases t with ⟨γ, P, Q, _⟩
  cases γ <;> first | rfl | (
    change (P.shape.card + Q.shape.card, P.shape.card + Q.shape.card) =
      (_ + _ + _ + _ + _, _)
    simp only [PaintedYoungDiagram.card_eq_sum_countSym]
    congr 1 <;> omega)

abbrev At (γ : RootType) (P Q : YoungDiagram) (z : Signs) :=
  {a : Ordinary γ P Q // weight a = z}

def ordinaryAt (γ : RootType) (P Q : YoungDiagram) (z : Signs) :
    {a : PBPSet γ P Q // a.val.signature = z} ≃ At γ P Q z :=
  (ordinary γ P Q).subtypeEquiv fun a ↦ (congrArg (· = z) (weight_eq a)).symm.to_iff

abbrev SelectedAt (xs : DualPart) (γ : RootType) (z : Signs) :=
  Σ w : Selected xs γ, At γ (L xs γ w.val) (R xs γ w.val) z

def selected (xs : DualPart) (γ : RootType) (z : Signs) :
    FixedFamily xs γ z ≃ SelectedAt xs γ z where
  toFun t := ⟨t.val.1, ordinaryAt _ _ _ z ⟨t.val.2, t.prop⟩⟩
  invFun t := ⟨⟨t.1, ((ordinaryAt _ _ _ z).symm t.2).val⟩,
    ((ordinaryAt _ _ _ z).symm t.2).prop⟩
  left_inv := by
    rintro ⟨⟨w, a⟩, ha⟩
    simp
  right_inv := by
    rintro ⟨w, a⟩
    simp

/-- The full disjoint union of Definition 2.24, on the shapes in (8.15). -/
def All (xs : DualPart) (s : Kind) (z : Signs) : Type :=
  match s with
  | .B => SelectedAt xs .Bplus z ⊕ SelectedAt xs .Bminus z
  | .Cstar => {t : AllPaperC xs // cellSignC t.2 = z}
  | .Dstar => {t : AllPaperD xs // cellSignD t.2 = z}
  | _ => SelectedAt xs (root s) z

/-- The special shape and the same symbol tests, as used in (2.19). -/
def Special (xs : DualPart) (s : Kind) (z : Signs) : Type :=
  match s with
  | .B => At .Bplus (L xs .Bplus ∅) (R xs .Bplus ∅) z ⊕
    At .Bminus (L xs .Bminus ∅) (R xs .Bminus ∅) z
  | .Cstar => {t : OriginalC xs ∅ // cellSignC t = z}
  | .Dstar => {t : OriginalD xs ∅ // cellSignD t = z}
  | _ => At (root s) (L xs (root s) ∅) (R xs (root s) ∅) z

variable {xs : DualPart} {s : Kind}

def allEquiv (h : OrbitInput xs (root s)) (z : Signs) :
    FamilyAt xs s z ≃ All xs s z :=
  match s with
  | .B => Equiv.sumCongr (selected _ _ _) (selected _ _ _)
  | .Cstar => (selectedCAt h z).symm
  | .Dstar => (selectedDAt h z).symm
  | .C | .D | .M => selected _ _ _

def specialEquiv (h : OrbitInput xs (root s)) (z : Signs) :
    SpecialAt xs s z ≃ Special xs s z :=
  match s with
  | .B => Equiv.sumCongr (ordinaryAt _ _ _ _) (ordinaryAt _ _ _ _)
  | .Cstar => ((columnsC h ∅).subtypeEquiv (fun a ↦
      (congrArg (· = z) (columnsC_sign h a)).symm.to_iff)).symm
  | .Dstar => ((columnsD h ∅).subtypeEquiv (fun a ↦
      (congrArg (· = z) (columnsD_sign h a)).symm.to_iff)).symm
  | .C | .D | .M => ordinaryAt _ _ _ _

open Construction (Markings)

/-- The complete change of shapes, preserving the ordered signature. -/
noncomputable def allSpecial (h : OrbitInput xs (root s)) (z : Signs) :
    All xs s z ≃ Special xs s z × Markings xs s :=
  (allEquiv h z).symm.trans ((Construction.extendedEquiv h z).trans
    (Equiv.prodCongr (specialEquiv h z) (Equiv.refl _)))

end BMSZ.Counting.Cells
