import CombUnipotent.Symmetric.MarkedChartSheets
import CombUnipotent.Symmetric.MarkedClassConjugacyTriple
import CombUnipotent.Symmetric.MarkedSheetCross

/-! # Unitary family coordinates on the two sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Frame
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature
open BMSZ.Counting.Roots
open BMSZ.Orbit

theorem sheet_parameter_comm {n : ℕ} {g : GroupLabel} {w : Fin n → ℤ} (P : SheetParameter g w) :
    IsMulCommutative P.triple.H := by
  rcases g with ⟨_|_, s⟩
  · exact (P.frame.plainEquiv rfl).isMulCommutative.mp inferInstance
  · exact P.frame.coverEquiv.isMulCommutative.mp inferInstance

theorem sheet_parameter_base {n : ℕ} {g : GroupLabel} {w : Fin n → ℤ} (P : SheetParameter g w) :
    P.x.baseWeight true P.frame.signed.matchingSigns w P.order = P.x.baseWeight true P.x.matchingSigns w P.order := by
  rw [P.marks]

theorem plain_class_at_base {n : ℕ} {s : Signs} {w : Fin n → ℤ} {x : Marked n}
    {B : Basis (Fin n) ℂ (V (false, s))} (f : x.UnitaryFrame (signatureSpace (false, s)) B)
    (a : S n) (b : Fin n → ℤ) (h : x.baseWeight true f.signed.matchingSigns w a = b)
    (γ : x.Ordinary true b) (ν : Fin n → ℤ) :
    (((plainClassEquiv f rfl a w).trans (Equiv.cast (congrArg (x.Ordinary true) h))).symm γ).val ν =
    (FiniteIrrep.line ((γ.atWeight (arrange a ν)).comp (f.plainEquiv rfl).symm.toMonoidHom)).classOf := by
  cases h
  exact plainClassEquiv_symm f rfl a w γ ν

theorem cover_class_at_base {n : ℕ} {s : Signs} {w : Fin n → ℤ} {x : Marked n}
    {B : Basis (Fin n) ℂ (V (true, s))} (f : x.UnitaryFrame (signatureSpace (true, s)) B)
    (a : S n) (b : Fin n → ℤ) (h : x.baseWeight true f.signed.matchingSigns w a = b)
    (γ : x.Genuine b) (ν : Fin n → ℤ) :
    (((coverClassEquiv f a w).trans (Equiv.cast (congrArg (x.Genuine) h))).symm γ).val ν =
    (FiniteIrrep.line ((γ.atWeight (arrange a ν)).comp f.coverEquiv.symm.toMonoidHom)).classOf := by
  cases h
  exact coverClassEquiv_symm f a w γ ν

theorem sheet_parameter_lines_conjugate {n : ℕ} {g : GroupLabel} {w : Fin n → ℤ}
    (P Q : SheetParameter g w) (hP : IsMulCommutative P.triple.H)
    (hQ : IsMulCommutative Q.triple.H) :
    (ClassTriple.ofLine P.triple hP).Conjugate (ClassTriple.ofLine Q.triple hQ) ↔ P.tag = Q.tag := by rw [class_conjugate_iff, ClassTriple.scalar_ofLine, ClassTriple.scalar_ofLine, SheetParameter.conjugate_iff]

theorem sheet_parameter_image {n : ℕ} {g : GroupLabel} {w : Fin n → ℤ} {p : ℕ} (hw : Coset p w)
    {T : Type 1} (u : T → SheetParameter g w) (hu : Function.Surjective u) (x : Marked n) :
    (∃ t, (u t).tag = x) ↔ sheetRange g p x := by
  rw [← SheetParameter.range_iff g hw x]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨u t, ht⟩
  · rintro ⟨P, hP⟩
    obtain ⟨t, rfl⟩ := hu P
    exact ⟨t, hP⟩

theorem sheet_parameter_order_only {n : ℕ} {g : GroupLabel} {w : Fin n → ℤ} {x : Marked n}
    {B : Basis (Fin n) ℂ (V g)} (f : x.UnitaryFrame (signatureSpace g) B) (hm : f.signed = x)
    (a d : S n) (ha : a = d) (u : x.unitaryParameters g.1 a x.matchingSigns (arrange a w))
    (v : x.unitaryParameters g.1 d x.matchingSigns (arrange d w)) :
    (⟨x,B,f,hm,a,u⟩ : SheetParameter g w) = ⟨x,B,f,hm,d,v⟩ := by
  subst d
  letI := x.unitary_subsingleton g.1 a x.matchingSigns (arrange a w)
  rw [Subsingleton.elim u v]

end BMSZ.Counting.Symmetric.Marked.Cartan
