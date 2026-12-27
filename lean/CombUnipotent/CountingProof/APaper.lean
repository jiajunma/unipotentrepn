import CombUnipotent.CountingProof.PaperPainting
import CombUnipotent.CountingProof.ACount

/-! # Paper paintings in type A (Counting, Definitions 2.8, 2.11 and 2.13)

The domain of a painting in the paper is the set of boxes. Extension by
dots outside the diagram has an inverse, and does not contribute extra
dots to either of the parity tests or to (2.5).
-/

namespace BMSZ.TypeA.Paper

open Orbit

variable {μ : YoungDiagram} {D : PaintedYoungDiagram}

abbrev Boxes (μ : YoungDiagram) := ↥μ.cells → DRCSymbol

/-- Extend an assignment on the actual cells to the whole quadrant. -/
def extend (f : Boxes μ) : PaintedYoungDiagram where
  shape := μ
  paint i j := if h : (i,j) ∈ μ.cells then f ⟨(i,j),h⟩ else .dot
  paint_outside _ _ h := dite_eq_right (fun hx ↦ h ((YoungDiagram.mem_cells _).mp hx))

theorem restrict_extend (f : Boxes μ) : (extend f).restrict μ rfl = f := by
  funext x
  exact dite_eq_left x.property

theorem extend_restrict (h : D.shape = μ) : extend (D.restrict μ h) = D :=
  PaintedYoungDiagram.restrict_injective rfl h (restrict_extend _)

/-- The shape is fixed, and hypotheses are tested only after extension. -/
def boxEquiv (μ : YoungDiagram) (P Q : PaintedYoungDiagram → Prop)
    (he : ∀ D, P D ↔ Q D) :
    {f : Boxes μ // P (extend f)} ≃ {D : PaintedYoungDiagram // D.shape = μ ∧ Q D} where
  toFun f := ⟨extend f.val,rfl,(he _).mp f.property⟩
  invFun d := ⟨d.val.restrict μ d.property.1,by
    rw [extend_restrict]
    exact (he _).mpr d.property.2⟩
  left_inv _ := Subtype.ext (restrict_extend _)
  right_inv d := Subtype.ext (extend_restrict d.property.1)

/-- Definition 2.11, with the Boolean selecting the quaternionic group. -/
structure GLType (q : Bool) (D : PaintedYoungDiagram) : Prop where
  valid : D.PaperValid
  symbols : ∀ i j, (i,j) ∈ D.shape →
    D.paint i j = .dot ∨ (q = false ∧ (D.paint i j = .c ∨ D.paint i j = .d))
  dots : ∀ j, colCount D .dot j % 2 = 0

/-- Definition 2.13 is the same for the linear and covering groups. -/
structure U (D : PaintedYoungDiagram) : Prop where
  valid : D.PaperValid
  symbols : ∀ i j, (i,j) ∈ D.shape →
    D.paint i j = .dot ∨ D.paint i j = .s ∨ D.paint i j = .r
  dots : ∀ i, rowCount D .dot i % 2 = 0

theorem real_iff (D : PaintedYoungDiagram) : GLType false D ↔ LinearOK D := by
  constructor
  · intro h
    refine ⟨h.valid.mono,?_,h.valid.col_c,h.valid.col_d,h.dots⟩
    intro i j
    by_cases hm : (i,j) ∈ D.shape
    · simpa using h.symbols i j hm
    · exact Or.inl (D.paint_outside i j hm)
  · intro h
    refine ⟨⟨D.paperCuts_iff.mpr h.mono,?_,?_,h.c,h.d⟩,?_,h.even⟩
    · intro i j k hj
      rcases h.colors i j with e|e|e <;> simp [e] at hj
    · intro i j k hj
      rcases h.colors i j with e|e|e <;> simp [e] at hj
    · intro i j _
      simpa using h.colors i j

theorem quat_iff (D : PaintedYoungDiagram) :
    GLType true D ↔ LinearOK D ∧ ∀ i j, D.paint i j = .dot := by
  constructor
  · intro h
    have hd (i j) : D.paint i j = .dot := by
      by_cases hm : (i,j) ∈ D.shape
      · simpa using h.symbols i j hm
      · exact D.paint_outside i j hm
    exact ⟨⟨h.valid.mono,fun i j ↦ Or.inl (hd i j),h.valid.col_c,h.valid.col_d,h.dots⟩,hd⟩
  · rintro ⟨h,hd⟩
    exact ⟨((real_iff _).mpr h).valid,fun i j _ ↦ Or.inl (hd i j),h.even⟩

theorem unitary_iff (D : PaintedYoungDiagram) : U D ↔ UnitaryOK D := by
  constructor
  · intro h
    refine ⟨h.valid.mono,?_,h.valid.row_s,h.valid.row_r,h.dots⟩
    intro i j
    by_cases hm : (i,j) ∈ D.shape
    · exact h.symbols i j hm
    · exact Or.inl (D.paint_outside i j hm)
  · intro h
    refine ⟨⟨D.paperCuts_iff.mpr h.mono,h.s,h.r,?_,?_⟩,fun i j _ ↦ h.colors i j,h.even⟩
    · intro j i k hi
      rcases h.colors i j with e|e|e <;> simp [e] at hi
    · intro j i k hi
      rcases h.colors i j with e|e|e <;> simp [e] at hi

abbrev PAPGL (q : Bool) (μ : YoungDiagram) := {f : Boxes μ // GLType q (extend f)}
abbrev PAPU (μ : YoungDiagram) := {f : Boxes μ // U (extend f)}

def papReal (μ : YoungDiagram) : PAPGL false μ ≃ AR μ := boxEquiv μ _ _ real_iff

def papQuat (μ : YoungDiagram) : PAPGL true μ ≃ AH μ :=
  (boxEquiv μ _ _ quat_iff).trans
    { toFun := fun d ↦ ⟨⟨d.val,d.property.1,d.property.2.1⟩,d.property.2.2⟩
      invFun := fun a ↦ ⟨a.val.val,a.val.property.1,a.val.property.2,a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

def papUnitary (μ : YoungDiagram) : PAPU μ ≃ UA μ := boxEquiv μ _ _ unitary_iff

/-- The two actual integers in (2.5), using doubled coordinates to
exclude any rounding. -/
theorem signature_iff (f : PAPU μ) (z : Signs) :
    signature (extend f.val) = z ↔
      2*z.1 = (extend f.val).countSym .dot + 2*(extend f.val).countSym .r ∧
      2*z.2 = (extend f.val).countSym .dot + 2*(extend f.val).countSym .s := by
  have h := unitary_first (papUnitary μ f)
  change 2*_ = (extend f.val).countSym .dot + 2*(extend f.val).countSym .r at h
  rw [signature,Prod.ext_iff]
  dsimp only
  omega

abbrev PAPShifted (μ : YoungDiagram) (m : ℕ) (z : Signs) :=
  {f : PAPU μ // addPair (signature (extend f.val)) m = z}

def papShifted (μ : YoungDiagram) (m : ℕ) (z : Signs) :
    PAPShifted μ m z ≃ Shifted μ m z :=
  (papUnitary μ).subtypeEquiv fun _ ↦ Iff.rfl

theorem pap_signature (f : PAPU μ) :
    (unitaryEquiv μ (papUnitary μ f)).val.sig = signature (extend f.val) :=
  unitary_signature (papUnitary μ f)

end BMSZ.TypeA.Paper
