import CombUnipotent.Symmetric.MarkedTopFamilyRegular
import CombUnipotent.Symmetric.MarkedChartLinear
import CombUnipotent.Symmetric.MarkedChartSheets
import CombUnipotent.Symmetric.MarkedSheetHomeo

/-! # Changing coordinates on topological families -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory BMSZ.Counting.Symmetric.Marked.Frame
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature

theorem plain_automatic {n : ℕ} {x : Marked n}
    {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
  (f : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false) (a : S n) (w : Fin n → ℤ) :
    AutomaticContinuity C (fun v : x.motions true ↦ (f.plainEquiv hg) (ray v))
    (matrixShift (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) := by
  letI : IsMulCommutative (Sheet.Lines C) :=
    (f.plainEquiv hg).isMulCommutative.mp inferInstance
  exact automatic_of_ordinary C _ _
    (x.actualWeight true f.signed.matchingSigns w a)
    (f.plainEquiv hg) (f.plain_symm_continuous hg)
    (fun ν χ ↦ (plain_differential_iff f hg a w ν χ).mp)

theorem cover_automatic {n : ℕ} {x : Marked n}
    {s : BMSZ.Orbit.Signs} {C : Basis (Fin n) ℂ (V (true, s))}
  (f : x.UnitaryFrame (signatureSpace (true, s)) C) (a : S n) (w : Fin n → ℤ) :
    AutomaticContinuity C (fun v : x.motions true ↦ f.coverEquiv (Det.up v))
    (matrixShift (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) := by
  letI : IsMulCommutative (Sheet.Lines C) := f.coverEquiv.isMulCommutative.mp inferInstance
  exact automatic_of_lifted C _ (x.actualWeight true f.signed.matchingSigns w a) _
    f.coverEquiv f.read_continuous (fun ν χ ↦ (cover_differential_iff f a w ν χ).mp)

end BMSZ.Counting.Symmetric.Marked.Cartan
