import CombUnipotent.Symmetric.MarkedShiftCoordinates

/-! # The two unitary sheets in Counting Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n}

section Plain

variable {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
  (f : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false)
  (a : S n) (w ν : Fin n → ℤ)

theorem plain_matrix_delta :
    matrixDelta (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map (Sheet.Lines C).subtype) C a =
      weight C (fun i ↦ (x.delta2 true a f.signed.matchingSigns i : ℂ) / 2) :=
  (f.plain_coordinates hg).matrixDelta_eq f.signed.matchingSigns
    (fun _ _ h ↦ sheet_commonCompact_iff f h) a

theorem plain_shift :
    matrixShift (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map (Sheet.Lines C).subtype) C a w ν =
      weight C (fun i ↦ (x.actualWeight true f.signed.matchingSigns w a ν i : ℂ) / 2) :=
  (f.plain_coordinates hg).matrixShift_eq f.signed.matchingSigns
    (fun _ _ h ↦ sheet_commonCompact_iff f h) a w ν

theorem plain_differential_iff (χ : Sheet.Lines C →* ℂ) :
    HasCartanDifferential C (fun v : x.motions true ↦ (f.plainEquiv hg) (ray v)) χ
      (matrixShift (Sheet.linear g) (scalar g)
        (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map (Sheet.Lines C).subtype) C a w ν) ↔
        HasWeight (χ.comp (f.plainEquiv hg).toMonoidHom)
          (x.actualWeight true f.signed.matchingSigns w a ν) :=
  pullback_differential_iff C (f.plainEquiv hg) χ _ _ (plain_shift f hg a w ν)

end Plain

section Cover

variable {s : BMSZ.Orbit.Signs} {C : Basis (Fin n) ℂ (V (true, s))}
  (f : x.UnitaryFrame (signatureSpace (true, s)) C)
  (a : S n) (w ν : Fin n → ℤ)

theorem cover_matrix_delta :
    matrixDelta (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map (Sheet.Lines C).subtype) C a =
      weight C (fun i ↦ (x.delta2 true a f.signed.matchingSigns i : ℂ) / 2) :=
  f.cover_coordinates.matrixDelta_eq f.signed.matchingSigns
    (fun _ _ h ↦ sheet_commonCompact_iff f h) a

theorem cover_shift :
    matrixShift (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map (Sheet.Lines C).subtype) C a w ν =
      weight C (fun i ↦ (x.actualWeight true f.signed.matchingSigns w a ν i : ℂ) / 2) :=
  f.cover_coordinates.matrixShift_eq f.signed.matchingSigns
    (fun _ _ h ↦ sheet_commonCompact_iff f h) a w ν

theorem cover_differential_iff (χ : Sheet.Lines C →* ℂ) :
    HasCartanDifferential C (fun v : x.motions true ↦ f.coverEquiv (Det.up v)) χ
      (matrixShift (Sheet.linear (true, s)) (scalar (true, s))
        ((x.circleCover.map f.coverEquiv.toMonoidHom).map (Sheet.Lines C).subtype) C a w ν) ↔
        Det.HasLiftWeight (χ.comp f.coverEquiv.toMonoidHom)
          (x.actualWeight true f.signed.matchingSigns w a ν) :=
  pullback_lift_differential_iff C f.coverEquiv χ _ _ (cover_shift f a w ν)

end Cover

end BMSZ.Counting.Symmetric.Marked.Cartan
