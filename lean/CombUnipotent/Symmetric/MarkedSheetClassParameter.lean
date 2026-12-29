import CombUnipotent.Symmetric.MarkedSheetClassFamilies

/-! # The quotient of unitary class parameters by simultaneous conjugation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant Roots
open Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p : ℕ}

/-- The frame determines the signs of the fixed lines. The irreducible class family
satisfies the equations on the corresponding line subgroup. -/
structure SheetClassParameter (g : GroupLabel) (w : Fin n → ℤ) where
  x : Marked n
  B : Basis (Fin n) ℂ (V g)
  frame : x.UnitaryFrame (signatureSpace g) B
  marks : frame.signed = x
  order : S n
  family : sheetClassFamilies frame order w

namespace SheetClassParameter

variable {g : GroupLabel} {w : Fin n → ℤ} (P Q : SheetClassParameter g w)

def toScalar : SheetParameter g w :=
  ⟨P.x, P.B, P.frame, P.marks, P.order, sheetClassEquiv P.frame P.order w P.marks P.family⟩

def ofScalar (T : SheetParameter g w) : SheetClassParameter g w :=
  ⟨T.x, T.B, T.frame, T.marks, T.order, (sheetClassEquiv T.frame T.order w T.marks).symm T.family⟩

theorem ofScalar_toScalar : ofScalar P.toScalar = P := by
  rcases P with ⟨x, B, f, h, a, Γ⟩
  exact congrArg (fun u ↦ (⟨x, B, f, h, a, u⟩ : SheetClassParameter g w))
    ((sheetClassEquiv f a w h).symm_apply_apply Γ)

theorem toScalar_ofScalar (T : SheetParameter g w) : (ofScalar T).toScalar = T := by
  rcases T with ⟨x, B, f, h, a, γ⟩
  exact congrArg (fun u ↦ (⟨x, B, f, h, a, u⟩ : SheetParameter g w))
    ((sheetClassEquiv f a w h).apply_symm_apply γ)

def scalarEquiv (g : GroupLabel) (w : Fin n → ℤ) :
    SheetClassParameter g w ≃ SheetParameter g w :=
  ⟨toScalar, ofScalar, ofScalar_toScalar, toScalar_ofScalar⟩

def triple : ClassTriple n (Sheet.linear g) :=
  ⟨P.B, P.order, sheet_parameter_comm P.toScalar, sheetClassesRead P.frame P.order w P.family⟩

theorem ofScalar_at (T : SheetParameter g w) (ν : Fin n → ℤ) :
    (ofScalar T).triple.Γ ν = (FiniteIrrep.line (T.triple.χ ν)).classOf :=
  sheetClassEquiv_symm T ν

theorem class_at (ν : Fin n → ℤ) :
    P.triple.Γ ν = (FiniteIrrep.line (P.toScalar.triple.χ ν)).classOf :=
  (congrArg (fun Γ ↦ sheetClassesRead P.frame P.order w Γ ν)
    ((sheetClassEquiv P.frame P.order w P.marks).symm_apply_apply P.family).symm).trans
      (ofScalar_at P.toScalar ν)

theorem triple_eq :
    P.triple = ClassTriple.ofLine P.toScalar.triple (sheet_parameter_comm P.toScalar) :=
  congrArg (fun Γ ↦ ClassTriple.mk P.B P.order P.triple.comm Γ)
    (funext P.class_at)

theorem triple_scalar : P.triple.scalar = P.toScalar.triple := by
  rw [triple_eq, ClassTriple.scalar_ofLine]

def tag : Marked n := P.toScalar.tag

theorem conjugate_iff : P.triple.Conjugate Q.triple ↔ P.tag = Q.tag := by
  rw [P.triple_eq, Q.triple_eq]
  exact sheet_parameter_lines_conjugate _ _ _ _

theorem range_iff (g : GroupLabel) (hw : Coset p w) (x : Marked n) :
    (∃ P : SheetClassParameter g w, P.tag = x) ↔ sheetRange g p x :=
  sheet_parameter_image hw (scalarEquiv g w) (scalarEquiv g w).surjective x

def conjugacy (g : GroupLabel) (w : Fin n → ℤ) : Setoid (SheetClassParameter g w) :=
  parameterSetoid (fun P Q ↦ P.triple.Conjugate Q.triple) tag conjugate_iff

abbrev Classes (g : GroupLabel) (w : Fin n → ℤ) := Quotient (conjugacy g w)

def quotientEquiv (g : GroupLabel) (hw : Coset p w) :
    Classes g w ≃ {x : Marked n // sheetRange g p x} :=
  classEquiv _ _ conjugate_iff _ (range_iff g hw)

theorem quotientEquiv_mk (hw : Coset p w) :
    (quotientEquiv g hw (Quotient.mk _ P)).val = P.tag := rfl

end SheetClassParameter
end BMSZ.Counting.Symmetric.Marked.Cartan
