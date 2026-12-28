import CombUnipotent.Theory.SiegelGenerationExponential

/-! # A real infinitesimal rotation on an isotropic eigenpair -/

noncomputable section

namespace BMSZ.Theory.SiegelGeneration
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation
open SiegelEigenline NormedSpace

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

theorem exp_vector (h : X *ᵥ v = z • v) : exp X *ᵥ v = Complex.exp z • v := by
  by_cases hv : v = 0
  · simp [hv]
  have he := congrArg (fun M ↦ M *ᵥ v) (exp_mul (eigen h))
  simpa only [← mulVec_mulVec,fixes hv,smul_mulVec] using he

def logarithm (Q : Form (Fin m) b) (v : Fin m → ℂ) (z : ℂ) :=
  Complex.log z • (projector v - Q.sharp (projector v))

theorem real (hu : Q.Jᴴ = Q.T) (v : Fin m → ℂ) (hz : star z * z = 1) :
    SiegelInfinitesimal.Real Q (logarithm Q v z) := by
  have hs : Q.sharp (logarithm Q v z) = -logarithm Q v z := by
    rw [logarithm,map_smul,map_sub,Q.square,← neg_sub (projector v),smul_neg]
  refine ⟨?_,hs⟩
  rw [hs,logarithm,conjTranspose_smul,conjTranspose_sub,self,dual_self hu,imaginary hz,neg_smul]

theorem maps (h : null Q v) (hv : v ≠ 0) (hz : star z * z = 1) :
    exp (logarithm Q v z) *ᵥ v = z • v := by
  have hl : logarithm Q v z *ᵥ v = Complex.log z • v := by
    rw [logarithm,smul_mulVec,sub_mulVec,fixes hv,dual_kills h hv,sub_zero]
  rw [exp_vector hl,Complex.exp_log (right_ne_zero_of_mul_eq_one hz)]

theorem annihilates (h : Yᴴ * Y = 1) (hP : Pᴴ = P) (he : Y * P = z • P)
    (hz : z ≠ 1) (hw : Y *ᵥ w = w) : P *ᵥ w = 0 := by
  have hy : Yᴴ *ᵥ w = w := by
    have hu := mulVec_mulVec w Yᴴ Y
    rw [hw,h,one_mulVec] at hu
    exact hu
  have hk : star z ≠ 1 := fun he ↦ hz (by simpa using congrArg star he)
  have ht := congrArg (fun M ↦ M *ᵥ w) (adjoint_eigen hP he)
  simp only [← mulVec_mulVec,hy,smul_mulVec] at ht
  by_contra hn
  apply hk
  exact smul_left_injective ℂ hn (ht.symm.trans (one_smul _ _).symm)

theorem preserves (hu : Q.Jᴴ = Q.T) (h : SiegelWitt.Isometry Q Y)
    (he : Y *ᵥ v = z • v) (hz : z ≠ 1) (hw : Y *ᵥ w = w) :
    exp (logarithm Q v z) *ᵥ w = w := by
  have hk : star z ≠ 1 := fun he ↦ hz (by simpa using congrArg star he)
  have hx : logarithm Q v z *ᵥ w = (0:ℂ) • w := by
    rw [logarithm,smul_mulVec,sub_mulVec,annihilates h.unitary (self _) (eigen he) hz hw,
      annihilates h.unitary (dual_self hu v) (dual_eigen h he) hk hw,
      sub_zero,smul_zero,zero_smul]
  rw [exp_vector hx,Complex.exp_zero,one_smul]

end BMSZ.Theory.SiegelGeneration
