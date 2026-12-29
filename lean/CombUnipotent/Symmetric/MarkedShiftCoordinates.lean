import CombUnipotent.Symmetric.MarkedShiftPositive
import CombUnipotent.Symmetric.MarkedShiftPullback
import CombUnipotent.Symmetric.MarkedShiftDefinition
import CombUnipotent.Symmetric.MarkedCompactPairs
import CombUnipotent.Symmetric.MarkedSheetDirections
import CombUnipotent.Symmetric.MarkedMatrixDirections

/-! # Substituting the common compact subgroup test in the two root sums -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G W : Type*} [Group G] [TopologicalSpace G] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {x : Marked n} {u : Bool} {B : Basis (Fin n) ℂ W}
  {ρ : G →* W ≃ₗ[ℂ] W} {φ : G →* ℂ} {K : Subgroup G}
  (h : CircleCoordinates ρ φ K B x u) (C : Fin n → Fin n → Prop)
  (hc : ∀ i j, x.imaginary u i j → (commonCompact ρ φ B (root B i j) ↔ C i j))
  (a : S n)

include hc in
theorem classified_delta :
    x.delta2 u a (compactPairs B (commonCompact ρ φ B)) = x.delta2 u a C :=
  delta2_positive_congr a C _ (restrict_imaginary a C _ hc)

include h hc

theorem CircleCoordinates.matrixDelta_eq :
    matrixDelta ρ φ K B a = weight B (fun i ↦ (x.delta2 u a C i : ℂ) / 2) :=
  correction_of_delta2 B h a (commonCompact ρ φ B) C (classified_delta C hc a)

theorem CircleCoordinates.matrixShift_eq (w ν : Fin n → ℤ) :
    matrixShift ρ φ K B a w ν =
      weight B (fun i ↦ (x.actualWeight u C w a ν i : ℂ) / 2) :=
  shift_of_actual B h a (commonCompact ρ φ B) C w ν
    (actual_of_delta2 a C _ (classified_delta C hc a) w ν)

end BMSZ.Counting.Symmetric.Marked.Cartan
