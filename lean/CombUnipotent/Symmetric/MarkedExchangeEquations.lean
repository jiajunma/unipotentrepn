import CombUnipotent.Symmetric.MarkedExchangeModel
import CombUnipotent.Symmetric.MarkedPlaneTangent
import CombUnipotent.Symmetric.MarkedPlaneFrames
import CombUnipotent.Symmetric.MarkedHermitianSigns

/-! # Matrix and Hermitian equations for the expanding direction -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard BMSZ.Counting.Symmetric
open BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.Cartan
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem skew_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    (Q : Hermitian V) (A : End ℂ V) (h : ∀ i j, Q.B (A (B i)) (B j) + Q.B (B i) (A (B j)) = 0)
    (v w : V) :
    Q.B (A v) w + Q.B v (A w) = 0 := by
  have he (j : Fin n) : (Q.left (B j)).comp A + Q.left (A (B j)) = 0 :=
    B.ext (fun i ↦ h i j)
  have hl (i : Fin n) : Q.B (A w) (B i) + Q.B w (A (B i)) = 0 := by
    exact DFunLike.congr_fun (he i) w
  have hw : (Q.left w).comp A + Q.left (A w) = 0 := by
    apply B.ext
    intro i
    change Q.B (A (B i)) w + Q.B (B i) (A w) = 0
    have hc := congrArg (fun z : ℂ ↦ conj z) (hl i)
    rw [map_add, map_zero, Q.herm, Q.herm, add_comm] at hc
    exact hc
  exact DFunLike.congr_fun hw v

end BMSZ.Counting.Symmetric.Marked.Cartan
