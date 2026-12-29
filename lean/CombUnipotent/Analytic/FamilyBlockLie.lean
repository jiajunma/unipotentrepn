import CombUnipotent.Analytic.FamilySupported
import CombUnipotent.Analytic.FamilyModel

/-! # Preservation of the Lie product by a supported matrix -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_single_lie {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (v w :
    Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) ⁅v,w⁆ =
      ⁅(LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v, (LinearMap.single ℂ
      (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) w⁆ := by
  have h : ((LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v) i = v := by
    simp
  have heq := family_single_bracket (n := n) i
    ((LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v) w
  rw [h] at heq
  exact heq.symm

end BMSZ.Counting.Analytic
