import CombUnipotent.Symmetric.MarkedShiftCoordinates

/-! # The differential equation on the linear and unitary line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W}

section Linear

variable {q : Bool} {X : LinearData q W} (f : x.LinearFrame X B)
  (a : S n) (w ν : Fin n → ℤ)

theorem linear_matrix_delta :
    letI := matrixTopology B
    matrixDelta X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a =
      weight B (fun i ↦ (x.delta2 false a (fun _ _ ↦ q = true) i : ℂ) / 2) := by
  let := matrixTopology B
  exact f.linear_coordinates.matrixDelta_eq (fun _ _ ↦ q = true)
    (fun _ _ h ↦ linear_commonCompact_iff f h) a

theorem linear_shift :
    letI := matrixTopology B
    matrixShift X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w ν =
      weight B (fun i ↦ (x.actualWeight false (fun _ _ ↦ q = true) w a ν i : ℂ) / 2) := by
  let := matrixTopology B
  exact f.linear_coordinates.matrixShift_eq (fun _ _ ↦ q = true)
    (fun _ _ h ↦ linear_commonCompact_iff f h) a w ν

theorem linear_differential_iff (χ : lineGroup B X.group.subtype →* ℂ) :
    letI := matrixTopology B
    HasCartanDifferential B (fun v : x.motions false ↦ f.linearEquiv (ray v)) χ
      (matrixShift X.group.subtype 1
        (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
          (lineGroup B X.group.subtype).subtype) B a w ν) ↔
        HasWeight (χ.comp f.linearEquiv.toMonoidHom)
          (x.actualWeight false (fun _ _ ↦ q = true) w a ν) := by
  let := matrixTopology B
  exact pullback_differential_iff B f.linearEquiv χ _ _ (linear_shift f a w ν)

end Linear

section Unitary

variable [FiniteDimensional ℂ W] {X : UnitaryData W} (f : x.UnitaryFrame X B)
  (a : S n) (w ν : Fin n → ℤ)

theorem unitary_matrix_delta :
    letI := matrixTopology B
    matrixDelta X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a =
      weight B (fun i ↦ (x.delta2 true a f.signed.matchingSigns i : ℂ) / 2) := by
  let := matrixTopology B
  exact f.unitary_coordinates.matrixDelta_eq f.signed.matchingSigns
    (fun _ _ h ↦ unitary_commonCompact_iff f h) a

theorem unitary_shift :
    letI := matrixTopology B
    matrixShift X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w ν =
      weight B (fun i ↦ (x.actualWeight true f.signed.matchingSigns w a ν i : ℂ) / 2) := by
  let := matrixTopology B
  exact f.unitary_coordinates.matrixShift_eq f.signed.matchingSigns
    (fun _ _ h ↦ unitary_commonCompact_iff f h) a w ν

theorem unitary_differential_iff (χ : lineGroup B X.group.subtype →* ℂ) :
    letI := matrixTopology B
    HasCartanDifferential B (fun v : x.motions true ↦ f.unitaryEquiv (ray v)) χ
      (matrixShift X.group.subtype 1
        (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
          (lineGroup B X.group.subtype).subtype) B a w ν) ↔
        HasWeight (χ.comp f.unitaryEquiv.toMonoidHom)
          (x.actualWeight true f.signed.matchingSigns w a ν) := by
  let := matrixTopology B
  exact pullback_differential_iff B f.unitaryEquiv χ _ _ (unitary_shift f a w ν)

end Unitary

end BMSZ.Counting.Symmetric.Marked.Cartan
