import CombUnipotent.Symmetric.MarkedAxisUnitOperator
import CombUnipotent.Annihilator.HarishChandra

/-! # Smooth coordinate paths on a group presented in operator units -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV _root_.BMSZ.Counting.Symmetric.Marked.Frame
open scoped LieGroup ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : SmoothGroup} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
  (e : A.G ≃* (V →L[ℂ] V)ˣ)

def SmoothOperatorChart : Prop :=
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  ContMDiff 𝓘(ℝ,V →L[ℂ] V) 𝓘(ℝ,A.E) ∞ e.symm

def matrixCoordinate : A.G ≃* (V ≃ₗ[ℂ] V) :=
  e.trans (operatorUnits V).symm

variable (i : Fin n)

def matrixAxis (z : ℂ) : A.G := e.symm (axisUnit B i z)

theorem matrixAxis_zero : matrixAxis B e i 0 = 1 := by
  rw [matrixAxis, axisUnit_zero, map_one]

theorem matrixAxis_add (s t : ℂ) :
    matrixAxis B e i (s + t) = matrixAxis B e i s * matrixAxis B e i t := by
  unfold matrixAxis
  rw [axisUnit_add, map_mul]

theorem matrixAxis_smooth (he : SmoothOperatorChart e) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ (matrixAxis B e i) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  exact ContMDiff.comp he (axisUnit_smooth B i)

theorem matrixAxis_value (z : ℂ) :
    matrixCoordinate e (matrixAxis B e i z) = diag B (coordRay i z) := by
  change (operatorUnits V).symm (e (e.symm (operatorUnits V (diag B (coordRay i z))))) = _
  rw [e.apply_symm_apply, MulEquiv.symm_apply_apply]

theorem matrixAxis_derivative (v : V) (L : Dual ℂ V) :
    HasDerivAt (fun z ↦ L (matrixCoordinate e (matrixAxis B e i z) v))
      (L ((basisAxis B i).val v)) 0 := by
  simp_rw [matrixAxis_value]
  exact axisUnit_entry B i v L

end BMSZ.Counting.Symmetric.Marked.Cartan
