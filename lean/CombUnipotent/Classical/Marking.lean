import CombUnipotent.Classical.Weights
import CombUnipotent.MYD.PaintedChain

/-!
# From the infinitesimal vacuum character to the B → M marking

This step is conditional on the infinitesimal identity of Lemma 8.23.
The half-integral shift is the genuine identification of §9.3.
-/

open LinearMap

namespace PBP

/-- The same integer gives the differential after the genuine half twist
and the marking of every surviving branch, including a split lift. -/
theorem marked_lift_BM {τ υ : PBP} (hd : τ.IsDescent υ) (hm : τ.γ = .M)
    (A : τ.classicalSpace.k) (ζ : ℂ)
    (hv : 2 * ζ = -trace ℂ _ (τ.classicalSpace.targetAction υ.classicalSpace
      (τ.classicalSpace_dual_nextType υ hd.label) A))
    (E : ILS) (n : ℤ) (hs : E.sign = (↑υ.signature.1, ↑υ.signature.2)) :
    let j := (-((υ.classicalSpace.gradingSignature.1 : ℤ) -
      υ.classicalSpace.gradingSignature.2) - 1) / 2
    ζ - trace ℂ _ (τ.classicalSpace.positiveAction A) / 2 =
        (j : ℂ) * trace ℂ _ (τ.classicalSpace.positiveAction A) ∧
    ILS.thetaLift_BM E n = (ILS.thetaLiftToCMTerms E n).map
      (fun F ↦ ILS.charTwistCM F j) := by
  have hb : υ.γ = .Bplus ∨ υ.γ = .Bminus := by
    rw [hd.label, nextType, dif_pos hm]
    unfold descentType_M
    split <;> simp
  intro j
  refine ⟨?_, υ.thetaLift_BM_of_grading hb E n hs⟩
  have ho := υ.gradingSignature_B_odd hb
  have hj : 2 * j = -((υ.classicalSpace.gradingSignature.1 : ℤ) -
      υ.classicalSpace.gradingSignature.2) - 1 := by
    unfold j
    omega
  have hjc : 2 * (j : ℂ) = -((υ.classicalSpace.gradingSignature.1 : ℂ) -
      υ.classicalSpace.gradingSignature.2) - 1 := by exact_mod_cast hj
  rw [τ.classicalSpace.vacuum_target υ.classicalSpace
    (τ.classicalSpace_dual_nextType υ hd.label) A ζ hv]
  linear_combination -trace ℂ _ (τ.classicalSpace.positiveAction A) / 2 * hjc

end PBP
