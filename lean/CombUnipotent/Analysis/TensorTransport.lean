import CombUnipotent.Analysis.TensorMap
import CombUnipotent.Analysis.MatrixHaar

/-! # Covariance of products of coefficients before and after extension -/

noncomputable section
namespace BMSZ.Analysis

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- A bilinear form on two completed tensors gives an actual four-linear map. -/
def fourLinear (A : Pairing (CompletedTensor E F) (CompletedTensor U V)) :
    E →ₗ[ℂ] F →ₗ[ℂ] U →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y ↦ LinearMap.mk₂ ℂ
    (fun u v ↦ A (CompletedTensor.pure x y) (CompletedTensor.pure u v))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

namespace MatrixIntegral
open MeasureTheory

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {A : G → Pairing E U} {B : G → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dg A B P Q C)

theorem fourLinear_formula (x y u v) :
    fourLinear I.form x y u v = ∫ g, A g x u * B g y v ∂dg := I.formula x y u v

end MatrixIntegral

namespace Pairing

def pull (A : Pairing E F) (L : E →L[ℂ] E) (R : F →L[ℂ] F) : Pairing E F :=
  ((A.comp L.toLinearMap).flip.comp R.toLinearMap).flip

theorem continuous_pull (A : Pairing E F) (L : E →L[ℂ] E) (R : F →L[ℂ] F)
    (ha : Continuous fun z : E × F ↦ A z.1 z.2) :
    Continuous fun z : E × F ↦ pull A L R z.1 z.2 :=
  ha.comp (L.continuous.prodMap R.continuous)

end Pairing

/-- A relation on the pure coefficients determines it on the completed product. -/
theorem tensor_transport (A B : Pairing (CompletedTensor E F) (CompletedTensor U V))
    (ha : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ A z.1 z.2)
    (hb : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ B z.1 z.2)
    (L : E →L[ℂ] E) (M : F →L[ℂ] F) (R : U →L[ℂ] U) (S : V →L[ℂ] V)
    (h : ∀ x y u v, A (pureTensor (L x) (M y)) (pureTensor (R u) (S v)) =
      B (pureTensor x y) (pureTensor u v))
    (z w) : A (CompletedTensor.map L M z) (CompletedTensor.map R S w) = B z w := by
  have he := tensor_ext (Pairing.pull A (CompletedTensor.map L M) (CompletedTensor.map R S))
    B (Pairing.continuous_pull _ _ _ ha) hb (fun x y u v ↦ by
      change A (CompletedTensor.map L M (pureTensor x y))
        (CompletedTensor.map R S (pureTensor u v)) = _
      rw [CompletedTensor.map_pure, CompletedTensor.map_pure, h])
  exact congrArg (fun D ↦ D z w) he

/-- The adjointness relation between a translated coefficient and the
coefficient translated on the contragredient side. -/
theorem tensor_adjoint (A : Pairing (CompletedTensor E F) (CompletedTensor U V))
    (ha : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ A z.1 z.2)
    (L : E →L[ℂ] E) (M : F →L[ℂ] F) (R : U →L[ℂ] U) (S : V →L[ℂ] V)
    (h : ∀ x y u v, A (pureTensor (L x) (M y)) (pureTensor u v) =
      A (pureTensor x y) (pureTensor (R u) (S v))) :
    Pairing.Adjoint A (CompletedTensor.map L M).toLinearMap
      (CompletedTensor.map R S).toLinearMap := by
  let B := Pairing.pull A (ContinuousLinearMap.id ℂ _) (CompletedTensor.map R S)
  have hc : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ B z.1 z.2 :=
    Pairing.continuous_pull _ _ _ ha
  have he := tensor_transport A B ha hc L M (ContinuousLinearMap.id ℂ _)
    (ContinuousLinearMap.id ℂ _) (fun x y u v ↦ by
      change A _ (pureTensor u v) = A (pureTensor x y) (CompletedTensor.map R S (pureTensor u v))
      rw [CompletedTensor.map_pure]
      exact h x y u v)
  rw [CompletedTensor.map_id] at he
  exact he

end BMSZ.Analysis
