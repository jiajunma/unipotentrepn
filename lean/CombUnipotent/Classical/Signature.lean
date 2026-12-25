import CombUnipotent.Classical.Models
import CombUnipotent.Classical.Howe
import CombUnipotent.MYD

/-!
# From painted bipartitions to classical spaces

B⁺ and B⁻ are labels of the orthogonal algorithm. C and M have the same
underlying symplectic space. The genuine marking enters at the lift.
-/

noncomputable section
open BMSZ BMSZ.ClassicalSpace

namespace RootType

/-- Both ε and d have this value for the five labels in the PBP algorithm. -/
def formSign : RootType → ℂ
  | .Bplus | .Bminus | .D => 1
  | .C | .M => -1

/-- Coordinate realization with the prescribed ranks. -/
def realization (γ : RootType) (p q : ℕ) (h : γ = .C ∨ γ = .M → p = q) :
    ClassicalSpace (Coord p × Coord q) := by
  cases γ with
  | Bplus | Bminus | D => exact orthogonal p q
  | C | M =>
    have he : p = q := h (by simp)
    subst q
    exact symplectic p

theorem realization_spec (γ : RootType) (p q : ℕ) (h : γ = .C ∨ γ = .M → p = q) :
    (γ.realization p q h).gradingSignature = (p, q) ∧
    (γ.realization p q h).ε = γ.formSign ∧ (γ.realization p q h).d = γ.formSign := by
  cases γ with
  | Bplus | Bminus | D => exact ⟨orthogonal_signature p q, rfl, rfl⟩
  | C | M =>
    have he : p = q := h (by simp)
    subst q
    exact ⟨symplectic_signature p, rfl, rfl⟩

theorem formSign_dualDescent (γ : RootType) :
    γ.dualDescent.formSign = -γ.formSign := by
  cases γ <;> simp [dualDescent, formSign]

end RootType

namespace PBP

theorem signature_balanced (τ : PBP) (h : τ.γ = .C ∨ τ.γ = .M) :
    τ.signature.1 = τ.signature.2 := by
  rcases h with h | h <;> simp only [signature, h]

/-- The space of the real form indexed by τ. -/
def classicalSpace (τ : PBP) : ClassicalSpace (Coord τ.signature.1 × Coord τ.signature.2) :=
  τ.γ.realization _ _ τ.signature_balanced

theorem gradingSignature_eq (τ : PBP) : τ.classicalSpace.gradingSignature = τ.signature :=
  (τ.γ.realization_spec _ _ τ.signature_balanced).1

theorem classicalSpace_signs (τ : PBP) :
    τ.classicalSpace.ε = τ.γ.formSign ∧ τ.classicalSpace.d = τ.γ.formSign :=
  (τ.γ.realization_spec _ _ τ.signature_balanced).2

theorem classicalSpace_dual (τ υ : PBP) (h : υ.γ = τ.γ.dualDescent) :
    τ.classicalSpace.IsHoweDual υ.classicalSpace := by
  constructor
  · rw [υ.classicalSpace_signs.1, τ.classicalSpace_signs.1, h, RootType.formSign_dualDescent]
  · rw [υ.classicalSpace_signs.2, τ.classicalSpace_signs.2, h, RootType.formSign_dualDescent]

theorem gradingSignature_B_odd (τ : PBP) (h : τ.γ = .Bplus ∨ τ.γ = .Bminus) :
    (τ.classicalSpace.gradingSignature.1 + τ.classicalSpace.gradingSignature.2) % 2 = 1 := by
  rw [τ.gradingSignature_eq]
  rcases h with h | h <;> simp [signature, h] <;> omega

theorem gradingSignature_D_even (τ : PBP) (h : τ.γ = .D) :
    (τ.classicalSpace.gradingSignature.1 + τ.classicalSpace.gradingSignature.2) % 2 = 0 := by
  rw [τ.gradingSignature_eq]
  simp [signature, h]
  omega

/-- Uniform extraction, including B⁻ and M. Only C/M use the pre-twist. -/
def toACStepData (τ : PBP) (wp : PPSet) : ACStepData where
  γ := τ.γ
  p := τ.signature.1
  q := τ.signature.2
  ε_τ := τ.epsilon
  ε_wp := if τ.γ = .C ∨ τ.γ = .M then wp.epsilon else 0

theorem toACStepData_D (τ : PBP) (wp : PPSet) (h : τ.γ = .D) :
    τ.toACStepData wp = PBPInstantiation.toACStepData_D τ h := by
  simp [toACStepData, PBPInstantiation.toACStepData_D, h]

theorem toACStepData_Bplus (τ : PBP) (wp : PPSet) (h : τ.γ = .Bplus) :
    τ.toACStepData wp = PBPInstantiation.toACStepData_Bplus τ h := by
  simp [toACStepData, PBPInstantiation.toACStepData_Bplus, h]

theorem toACStepData_C (τ : PBP) (wp : PPSet) (h : τ.γ = .C) :
    τ.toACStepData wp = PBPInstantiation.toACStepData_C τ h wp := by
  simp [toACStepData, PBPInstantiation.toACStepData_C, h]

/-- For a B source the two graded dimensions determine the genuine twist. -/
theorem thetaLift_BM_of_grading (τ : PBP) (h : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (E : ILS) (n : ℤ) (hs : E.sign = (↑τ.signature.1, ↑τ.signature.2)) :
    ILS.thetaLift_BM E n = (ILS.thetaLiftToCMTerms E n).map (fun F ↦
      ILS.charTwistCM F ((-((τ.classicalSpace.gradingSignature.1 : ℤ) -
        τ.classicalSpace.gradingSignature.2) - 1) / 2)) := by
  have ho := τ.gradingSignature_B_odd h
  rw [τ.gradingSignature_eq] at ho ⊢
  have he : ((E.sign).1 + (E.sign).2) % 2 = 1 := by
    rw [hs]
    simp only
    omega
  rw [ILS.thetaLift_BM_vacuum_weight E n he, hs]

end PBP
