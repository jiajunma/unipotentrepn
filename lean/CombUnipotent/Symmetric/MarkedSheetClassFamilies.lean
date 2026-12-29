import CombUnipotent.Symmetric.MarkedSheetClassLift
import CombUnipotent.Symmetric.MarkedSheetClassTests

/-! # Ordered irreducible families on the two unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {g : GroupLabel} {B : Basis (Fin n) ℂ (V g)}
  (f : x.UnitaryFrame (signatureSpace g) B) (a : S n) (w : Fin n → ℤ)

/-- On the determinant cover the class at each point acts by minus one on the flip. -/
def sheetClassFamilies : Type 1 := by
  rcases g with ⟨_|_, s⟩
  · exact plainClassFamilies f rfl a w
  · exact coverClassFamilies f a w

def sheetClassesRead : sheetClassFamilies f a w →
    (Fin n → ℤ) → IrrepClasses (Sheet.Lines B) := by
  rcases g with ⟨_|_, s⟩
  · exact fun Γ : plainClassFamilies f rfl a w ↦ Γ.val
  · exact fun Γ : coverClassFamilies f a w ↦ Γ.val

/-- Change only the compactness predicate, along the equality of markings. -/
theorem sheetBase_eq (h : f.signed = x) :
    x.baseWeight true f.signed.matchingSigns w a = x.baseWeight true x.matchingSigns w a := by
  rw [h]

def sheetClassEquiv (h : f.signed = x) : sheetClassFamilies f a w ≃
    x.unitaryParameters g.1 a x.matchingSigns (arrange a w) := by
  rcases g with ⟨_|_, s⟩
  · exact (plainClassEquiv f rfl a w).trans
      (Equiv.cast (congrArg (x.Ordinary true) (sheetBase_eq f a w h)))
  · exact (coverClassEquiv f a w).trans
      (Equiv.cast (congrArg x.Genuine (sheetBase_eq f a w h)))

theorem sheetClassEquiv_symm {w : Fin n → ℤ} (T : SheetParameter g w) (ν : Fin n → ℤ) :
    sheetClassesRead T.frame T.order w
      ((sheetClassEquiv T.frame T.order w T.marks).symm T.family) ν =
        (FiniteIrrep.line (T.triple.χ ν)).classOf := by
  rcases g with ⟨_|_, s⟩
  · exact plain_class_at_base T.frame T.order _ (sheet_parameter_base T) T.ordinary ν
  · exact cover_class_at_base T.frame T.order _ (sheet_parameter_base T) T.genuine ν

end BMSZ.Counting.Symmetric.Marked.Cartan
