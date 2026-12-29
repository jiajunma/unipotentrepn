import CombUnipotent.Symmetric.MarkedChartSheets
import CombUnipotent.Symmetric.MarkedClassConjugacyTriple
import CombUnipotent.Symmetric.MarkedSheetCross

/-! # Tensor comparisons and descent on the unitary sheets -/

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

theorem plain_parameter_tensor {n : ℕ} {s : Signs} {w : Fin n → ℤ} {p : ℕ} (hw : Coset p w)
    (k : S n) (P : SheetParameter (false, s) w) (ν : Fin n → ℤ) :
    classTensor (FiniteIrrep.line (P.triple.χ ν)).classOf
    (FiniteIrrep.line ((SheetParameter.cross hw k P).triple.χ ν)).classOf
    ((P.x.latticeChar true (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)).comp (P.frame.plainEquiv rfl).symm.toMonoidHom) := by
  letI : IsMulCommutative P.triple.H :=
    (P.frame.plainEquiv rfl).isMulCommutative.mp inferInstance
  refine (classTensor_iff (G := P.triple.H)
    (FiniteIrrep.line (P.triple.χ ν))
    (FiniteIrrep.line ((SheetParameter.cross hw k P).triple.χ ν))
    rfl rfl _).mpr ?_
  refine (FiniteIrrep.class_twist (G := P.triple.H) _ _ _).mpr ?_
  refine (FiniteIrrep.character_line (G := P.triple.H)
    ((SheetParameter.cross hw k P).triple.χ ν)).trans ?_
  rw [FiniteIrrep.character_line (G := P.triple.H) (P.triple.χ ν)]
  exact MonoidHom.ext (fun t ↦ SheetParameter.plain_cross hw k P ν t)

theorem cover_parameter_tensor {n : ℕ} {s : Signs} {w : Fin n → ℤ} {p : ℕ} (hw : Coset p w)
    (k : S n) (P : SheetParameter (true, s) w) (ν : Fin n → ℤ) :
    classTensor (FiniteIrrep.line (P.triple.χ ν)).classOf
    (FiniteIrrep.line ((SheetParameter.cross hw k P).triple.χ ν)).classOf
    ((P.x.latticeChar true (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)).comp ((Det.project P.x).comp P.frame.coverEquiv.symm.toMonoidHom)) := by
  letI : IsMulCommutative P.triple.H :=
    P.frame.coverEquiv.isMulCommutative.mp inferInstance
  refine (classTensor_iff (G := P.triple.H)
    (FiniteIrrep.line (P.triple.χ ν))
    (FiniteIrrep.line ((SheetParameter.cross hw k P).triple.χ ν))
    rfl rfl _).mpr ?_
  refine (FiniteIrrep.class_twist (G := P.triple.H) _ _ _).mpr ?_
  refine (FiniteIrrep.character_line (G := P.triple.H)
    ((SheetParameter.cross hw k P).triple.χ ν)).trans ?_
  rw [FiniteIrrep.character_line (G := P.triple.H) (P.triple.χ ν)]
  exact MonoidHom.ext (fun t ↦ SheetParameter.cover_cross hw k P ν t)

end BMSZ.Counting.Symmetric.Marked.Cartan
