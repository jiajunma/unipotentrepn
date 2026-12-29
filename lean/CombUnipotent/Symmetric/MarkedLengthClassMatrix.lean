import CombUnipotent.Symmetric.MarkedLengthClassCoordinates

/-! # Simple actions with finite length on the actual line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Analysis.SectionTen
open Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x : Marked n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W} {g : GroupLabel} {s : BMSZ.Orbit.Signs}
  {U I : Type} [AddCommGroup U] [Module ℂ U] [Finite I]

theorem linear_length_classes {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B)
    (v : I → x.motions false) (c : Moment.Coordinate U → I → ℂ) :
    letI := matrixTopology B
    LengthComparison (h.linearEquiv.toMonoidHom.comp (x.circleGroup false).subtype)
      (alongRays (fun y : x.motions false ↦ h.linearEquiv (ray y)) v c) := by
  let := matrixTopology B
  exact ordinary_length_classes h.linearEquiv h.linear_homeomorph.continuous
    h.linear_homeomorph.symm.continuous v c

theorem unitary_length_classes {X : UnitaryData W} (h : x.UnitaryFrame X B)
    (v : I → x.motions true) (c : Moment.Coordinate U → I → ℂ) :
    letI := matrixTopology B
    LengthComparison (h.unitaryEquiv.toMonoidHom.comp (x.circleGroup true).subtype)
      (alongRays (fun y : x.motions true ↦ h.unitaryEquiv (ray y)) v c) := by
  let := matrixTopology B
  exact ordinary_length_classes h.unitaryEquiv h.unitary_homeomorph.continuous
    h.unitary_homeomorph.symm.continuous v c

theorem plain_length_classes {C : Basis (Fin n) ℂ (Axis g → ℂ)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false)
    (v : I → x.motions true) (c : Moment.Coordinate U → I → ℂ) :
    LengthComparison ((h.plainEquiv hg).toMonoidHom.comp (x.circleGroup true).subtype)
      (alongRays (fun y : x.motions true ↦ h.plainEquiv hg (ray y)) v c) :=
  ordinary_length_classes (h.plainEquiv hg) (h.plain_continuous hg)
    (h.plain_symm_continuous hg) v c

theorem cover_length_classes {C : Basis (Fin n) ℂ (Axis (true, s) → ℂ)}
    (h : x.UnitaryFrame (signatureSpace (true, s)) C)
    (v : I → x.motions true) (c : Moment.Coordinate U → I → ℂ) :
    LengthComparison (h.coverEquiv.toMonoidHom.comp x.circleCover.subtype)
      (alongRays (fun y : x.motions true ↦ h.coverEquiv (Det.up y)) v c) :=
  lifted_length_classes h.coverEquiv h.cover_continuous h.read_continuous v c

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
