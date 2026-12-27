import CombUnipotent.Cartans.RealMatrixOrthogonal

/-! # Conjugacy on real torus operators without choosing a matrix representative -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Matrix
namespace FormData

variable {I : Type} [DecidableEq I] [Fintype I]

def matrixOf (f : Vec I ≃ₗ[ℂ] Vec I) := (LinearMap.toMatrix' f.toLinearMap)ᵀ

theorem matrixOf_apply (f : Vec I ≃ₗ[ℂ] Vec I) (x : Vec I) : x ᵥ* matrixOf f = f x := by
  rw [matrixOf,Matrix.vecMul_transpose,← Matrix.mulVecLin_apply,LinearMap.mulVecLin_toMatrix']
  rfl

theorem matrixOf_entry (f : Vec I ≃ₗ[ℂ] Vec I) (i j : I) :
    matrixOf f i j = f (Pi.single i 1) j := LinearMap.toMatrix'_apply _ _ _

theorem matrixOf_det (f : Vec I ≃ₗ[ℂ] Vec I) :
    (matrixOf f).det = LinearMap.det f.toLinearMap := by
  rw [matrixOf,det_transpose,LinearMap.det_toMatrix']

theorem matrixOf_action (A : Matrix I I ℂ) (h : A.det = 1) :
    matrixOf (action A h) = A := by
  apply Matrix.vecMul_injective
  funext x
  exact matrixOf_apply _ _

theorem action_matrixOf (f : Vec I ≃ₗ[ℂ] Vec I) (h : (matrixOf f).det = 1) :
    action (matrixOf f) h = f := by
  ext x
  rw [action_apply,matrixOf_apply]

theorem action_det (A : Matrix I I ℂ) (h : A.det = 1) :
    LinearMap.det (action A h).toLinearMap = 1 := by
  rw [← matrixOf_det,matrixOf_action,h]

def scales (z : I → ℂ) (x : Vec I) : Vec I := fun i ↦ x i * z i

theorem diagonal_action (x z : Vec I) : x ᵥ* Matrix.diagonal z = scales z x :=
  funext (Matrix.vecMul_diagonal x z)

theorem intertwines_iff (f : Vec I ≃ₗ[ℂ] Vec I) (z w : Vec I) :
    matrixOf f * Matrix.diagonal z = Matrix.diagonal w * matrixOf f ↔
      ∀ x, scales z (f x) = f (scales w x) := by
  rw [← Matrix.vecMul_injective.eq_iff,funext_iff]
  simp only [← vecMul_vecMul,matrixOf_apply,diagonal_action]

end FormData

open Sum Lines RealTorus FormData
attribute [local instance] oddDecidable
variable {t s r : ℕ} {A : Type} [DecidableEq A] [Fintype A]

abbrev OddMap (t s r : ℕ) (A : Type) :=
  Vec (LinesOf t s r A ⊕ Unit) ≃ₗ[ℂ] Vec (LinesOf t s r A ⊕ Unit)

def scale (z : Diagonal t s r A) := scales (extend z.val)

def SO (positive : Bool) (f : OddMap t s r A) : Prop :=
  LinearMap.det f.toLinearMap = 1 ∧ f ∈ (odd t s r A positive).space.realGroup

theorem so_iff (positive : Bool) (f : OddMap t s r A) :
    SO positive f ↔ special (if positive then 1 else -1) (matrixOf f) := by
  rw [SO,odd_group,← matrixOf_det]
  exact ⟨fun h ↦ ⟨h.1,by rw [action_matrixOf]; exact h.2⟩,
    fun ⟨hd,hr⟩ ↦ ⟨hd,by rw [action_matrixOf] at hr; exact hr⟩⟩

def maps (f : OddMap t s r A) (z w : Diagonal t s r A) : Prop :=
  ∀ x, scale z (f x) = f (scale w x)

theorem maps_iff (f : OddMap t s r A) (z w : Diagonal t s r A) :
    maps f z w ↔ intertwines (matrixOf f) z w :=
  (FormData.intertwines_iff _ _ _).symm

def normal (f : OddMap t s r A) : Prop :=
  (∀ z, ∃ w, maps f z w) ∧ (∀ w, ∃ z, maps f z w)

theorem normal_iff (f : OddMap t s r A) : normal f ↔ normalizes (matrixOf f) := by
  simp only [normal,maps_iff]
  constructor
  · intro h
    constructor
    · intro z hz
      obtain ⟨w,hw⟩ := h.1 ⟨z,hz⟩
      exact ⟨w.val,w.property,hw⟩
    · intro w hw
      obtain ⟨z,hz⟩ := h.2 ⟨w,hw⟩
      exact ⟨z.val,z.property,hz⟩
  · intro h
    constructor
    · intro z
      obtain ⟨w,hw,he⟩ := h.1 _ z.property
      exact ⟨⟨w,hw⟩,he⟩
    · intro w
      obtain ⟨z,hz,he⟩ := h.2 _ w.property
      exact ⟨⟨z,hz⟩,he⟩

end BMSZ.Counting.RealMatrix
