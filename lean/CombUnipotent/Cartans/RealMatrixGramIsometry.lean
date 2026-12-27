import CombUnipotent.Cartans.RealMatrixGramFrame

/-! # Signature classifies real orthogonal spaces together with the Cartan involution -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

namespace RealBasis

open Sum
variable {p q : ℕ}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}

namespace Frame
variable (F : Frame C p q) (G : Frame D p q)

def mapTo : V ≃ₗ[ℂ] W := F.b.equiv G.b (Equiv.refl _)

theorem sends (i) : F.mapTo G (F.b i) = G.b i := F.b.equiv_apply i _ _

theorem intertwines (x : V) : F.mapTo G (C.J x) = D.J (F.mapTo G x) := by
  have h : (F.mapTo G).toLinearMap.comp C.J = D.J.comp (F.mapTo G).toLinearMap := by
    apply F.b.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,F.real,sends,G.real]
  exact DFunLike.congr_fun h x

theorem grading (x : V) : F.mapTo G (C.S x) = D.S (F.mapTo G x) := by
  have h : (F.mapTo G).toLinearMap.comp C.S = D.S.comp (F.mapTo G).toLinearMap := by
    apply F.b.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,F.grade,map_smul,sends,G.grade]
  exact DFunLike.congr_fun h x

theorem carries_h (x y : V) : D.h (F.mapTo G x) (F.mapTo G y) = C.h x y := by
  have hp (i) : (projection D (G.b i)).comp (F.mapTo G).toLinearMap =
      projection C (F.b i) := by
    apply F.b.ext
    intro j
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,project,sends,G.gram,F.gram]
  have hk : (projection D (F.mapTo G y)).comp (F.mapTo G).toLinearMap = projection C y := by
    apply F.b.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,project,sends]
    exact (D.h_conj _ _).symm.trans ((congrArg (starRingEnd ℂ)
      (show D.h (F.mapTo G y) (G.b i) = C.h y (F.b i) from DFunLike.congr_fun (hp i) y)).trans
        (C.h_conj _ _))
  exact DFunLike.congr_fun hk x

theorem recover_B (he : C.ε = 1) (hd : C.d = 1) (x y : V) :
    C.h (C.L x) (C.J y) = C.B x y := by
  rw [ClassicalSpace.h,C.L_sq,C.J_sq,he,hd,one_mul,one_smul,one_smul]

def equivalence (he : C.ε = 1) (hd : C.d = 1) (he' : D.ε = 1) (hd' : D.d = 1) :
    Isometry C D where
  map := F.mapTo G
  J := F.intertwines G
  h := F.carries_h G
  B x y := by
    have hl : F.mapTo G (C.L x) = D.L (F.mapTo G x) := by
      rw [C.L_eq_phase_S,D.L_eq_phase_S,map_smul,F.grading,hd,hd']
    rw [← recover_B he' hd',← recover_B he hd,← hl,← F.intertwines G,F.carries_h G]

end Frame

theorem isometry [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (he : C.ε = 1)
    (hd : C.d = 1) (he' : D.ε = 1) (hd' : D.d = 1) (hs : C.gradingSignature = D.gradingSignature) :
    Nonempty (Isometry C D) := by
  obtain ⟨F⟩ := exists_frame he hd hs
  obtain ⟨G⟩ := exists_frame he' hd' rfl
  exact ⟨F.equivalence G he hd he' hd'⟩

theorem isometry_iff [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (he : C.ε = 1)
    (hd : C.d = 1) (he' : D.ε = 1) (hd' : D.d = 1) :
    Nonempty (Isometry C D) ↔ C.gradingSignature = D.gradingSignature := by
  refine ⟨?_,isometry he hd he' hd'⟩
  rintro ⟨P⟩
  apply C.gradingSignature_eq_of_isometry D P.map
  intro x
  rw [ClassicalSpace.H,ClassicalSpace.H,← P.J,P.B,hd,hd']
end RealBasis

end BMSZ.Counting.RealMatrix.Regular
