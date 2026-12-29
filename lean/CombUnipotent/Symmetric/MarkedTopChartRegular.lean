import CombUnipotent.Symmetric.MarkedTopChartModels
import CombUnipotent.Symmetric.MarkedTopChartTransfer

/-! # The shifted differential supplies continuity, smoothness and the entry bound -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W}

section Linear

variable {q : Bool} {X : LinearData q W} (f : x.LinearFrame X B)
  (a : S n) (w : Fin n → ℤ)

theorem linear_matrix_regular :
    letI := matrixTopology B
    ∀ ν χ, HasCartanDifferential B (fun v : x.motions false ↦ f.linearEquiv (ray v)) χ
      (matrixShift X.group.subtype 1
        (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
          (lineGroup B X.group.subtype).subtype) B a w ν) →
      RegularWeight f.linearEquiv.symm.toMonoidHom χ
        (x.actualWeight false (fun _ _ ↦ q = true) w a ν) := by
  letI := matrixTopology B
  letI := f.linearEquiv.isMulCommutative.mp inferInstance
  exact differential_regular B (fun v : x.motions false ↦ f.linearEquiv (ray v))
    (matrixShift X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) (x.actualWeight false (fun _ _ ↦ q = true) w a)
    (.id _) f.linearEquiv f.linear_homeomorph.symm.continuous
    (fun μ ψ hψ ↦ ((linear_differential_iff f a w μ ψ).mp hψ).regular)

theorem linear_automatic :
    letI := matrixTopology B
    AutomaticContinuity B (fun v : x.motions false ↦ f.linearEquiv (ray v))
      (matrixShift X.group.subtype 1
        (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
          (lineGroup B X.group.subtype).subtype) B a w) := by
  letI := matrixTopology B
  exact fun ν χ hχ ↦ (linear_matrix_regular f a w ν χ hχ).1

end Linear

section Unitary

variable [FiniteDimensional ℂ W] {X : UnitaryData W} (f : x.UnitaryFrame X B)
  (a : S n) (w : Fin n → ℤ)

theorem unitary_matrix_regular :
    letI := matrixTopology B
    ∀ ν χ, HasCartanDifferential B (fun v : x.motions true ↦ f.unitaryEquiv (ray v)) χ
      (matrixShift X.group.subtype 1
        (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
          (lineGroup B X.group.subtype).subtype) B a w ν) →
      RegularWeight f.unitaryEquiv.symm.toMonoidHom χ
        (x.actualWeight true f.signed.matchingSigns w a ν) := by
  letI := matrixTopology B
  letI := f.unitaryEquiv.isMulCommutative.mp inferInstance
  exact differential_regular B (fun v : x.motions true ↦ f.unitaryEquiv (ray v))
    (matrixShift X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) (x.actualWeight true f.signed.matchingSigns w a)
    (.id _) f.unitaryEquiv f.unitary_homeomorph.symm.continuous
    (fun μ ψ hψ ↦ ((unitary_differential_iff f a w μ ψ).mp hψ).regular)

theorem unitary_automatic :
    letI := matrixTopology B
    AutomaticContinuity B (fun v : x.motions true ↦ f.unitaryEquiv (ray v))
      (matrixShift X.group.subtype 1
        (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
          (lineGroup B X.group.subtype).subtype) B a w) := by
  letI := matrixTopology B
  exact fun ν χ hχ ↦ (unitary_matrix_regular f a w ν χ hχ).1

end Unitary

end BMSZ.Counting.Symmetric.Marked.Cartan
