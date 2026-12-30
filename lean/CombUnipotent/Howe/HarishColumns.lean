import CombUnipotent.Howe.HarishCharacter
import CombUnipotent.Howe.CenterAlgebraChange
import CombUnipotent.Theory.JAMSColumnSkew

/-! # Matrix coordinates for endomorphisms, skew elements and isometries -/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation
open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {n : ℕ} {f : Family} (b : Adaptation P n f)

open Matrix

def columns : End ℂ V ≃ₐ[ℂ] Mat n :=
  (b.b.symm.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

theorem columns_entry (A : End ℂ V) (i j : Fin n) :
    b.columns A i j = b.entry A i j := rfl

def pullForm : LinearMap.BilinForm ℂ (Fin n → ℂ) :=
  P.B.comp b.b.toLinearMap b.b.toLinearMap

theorem pullForm_matrix : b.pullForm.toMatrix' = f.gram n := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix'_apply]
  exact b.gram i j

def column (A : End ℂ V) : End ℂ (Fin n → ℂ) :=
  b.b.symm.toLinearMap.comp (A.comp b.b.toLinearMap)

theorem column_apply (A : End ℂ V) (x : Fin n → ℂ) :
    b.b (b.column A x) = A (b.b x) := b.b.apply_symm_apply _

theorem columns_skew (A : End ℂ V) :
    b.columns A ∈ skewAdjointMatricesLieSubalgebra (f.gram n) ↔ A ∈ P.g := by
  change LinearMap.toMatrix' (b.column A) ∈ _ ↔ _
  rw [← b.pullForm_matrix,Family.column_skew_iff]
  constructor
  · intro h u v
    obtain ⟨x,rfl⟩ := b.b.surjective u
    obtain ⟨y,rfl⟩ := b.b.surjective v
    have e : P.B (b.b (b.column A x)) (b.b y) + P.B (b.b x) (b.b (b.column A y)) = 0 := h x y
    rwa [column_apply,column_apply] at e
  · intro h x y
    change P.B (b.b (b.column A x)) (b.b y) + P.B (b.b x) (b.b (b.column A y)) = 0
    rw [column_apply,column_apply,h]

theorem columns_isometry (A : End ℂ V) :
    (b.columns A)ᵀ * f.gram n * b.columns A = f.gram n ↔
      ∀ u v, P.B (A u) (A v) = P.B u v := by
  change (LinearMap.toMatrix' (b.column A))ᵀ * _ * LinearMap.toMatrix' (b.column A) = _ ↔ _
  rw [← b.pullForm_matrix,← LinearMap.BilinForm.toMatrix'_comp,
    LinearMap.BilinForm.toMatrix'.injective.eq_iff]
  constructor
  · intro h u v
    obtain ⟨x,rfl⟩ := b.b.surjective u
    obtain ⟨y,rfl⟩ := b.b.surjective v
    have e : P.B (b.b (b.column A x)) (b.b (b.column A y)) = P.B (b.b x) (b.b y) :=
      congrArg (fun B : LinearMap.BilinForm ℂ (Fin n → ℂ) ↦ B x y) h
    rwa [column_apply,column_apply] at e
  · intro h
    refine LinearMap.ext (fun x ↦ LinearMap.ext (fun y ↦ ?_))
    change P.B (b.b (b.column A x)) (b.b (b.column A y)) = P.B (b.b x) (b.b y)
    rw [column_apply,column_apply,h]

end BMSZ.Howe.JointTest.Adaptation
