import CombUnipotent.Analysis.ProjectiveSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Products of two matrix coefficients and extension to completed tensors
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace MeasureTheory
open scoped TensorProduct

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private def prodDual (f : U →ₗ[ℂ] ℂ) (g : V →ₗ[ℂ] ℂ) : U ⊗[ℂ] V →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun u v ↦ f u * g v)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm]))

private theorem prodDual_tmul (f : U →ₗ[ℂ] ℂ) (g : V →ₗ[ℂ] ℂ) (u v) :
    prodDual f g (u ⊗ₜ[ℂ] v) = f u * g v := rfl

private def pairRaw (A : Pairing E U) (B : Pairing F V) :
    Pairing (E ⊗[ℂ] F) (U ⊗[ℂ] V) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun x y ↦ prodDual (A x) (B y))
    (by intros; ext u v; simp [prodDual_tmul, add_mul])
    (by intros; ext u v; simp [prodDual_tmul, mul_assoc])
    (by intros; ext u v; simp [prodDual_tmul, mul_add])
    (by intros; ext u v; simp [prodDual_tmul, mul_left_comm]))

/-- Product pairing for the two tensor factors in (6.7) or (7.3). -/
def tensorPair (A : Pairing E U) (B : Pairing F V) :
    Pairing (Projective E F) (Projective U V) := pairRaw A B

@[simp] theorem tensorPair_elementary (A : Pairing E U) (B : Pairing F V) (x y u v) :
    tensorPair A B (Projective.elementary x y) (Projective.elementary u v) =
      A x u * B y v := rfl

theorem Projective.induct {P : Projective E F → Prop} (z : Projective E F)
    (h : ∀ x y, P (Projective.elementary x y)) (ha : ∀ x y, P x → P y → P (x + y)) :
    P z := TensorProduct.inductionOn (motive := P) z h ha

/-- A check on simple tensors suffices for the whole algebraic product. -/
theorem tensor_bound (B : Pairing (Projective E F) (Projective U V))
    {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {s : Seminorm ℂ V}
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y u v, ‖B (Projective.elementary x y) (Projective.elementary u v)‖ ≤
      C * (p x * q y) * (r u * s v)) (z w) :
    ‖B z w‖ ≤ C * Projective.gauge p q z * Projective.gauge r s w :=
  (tensorGenerators p q).bilinear (tensorGenerators r s) B hc
    (fun i j ↦ h i.1 i.2 j.1 j.2) z w

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- A single seminorm on the completed tensor works for every parameter. -/
def tensorGauge {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q) : Seminorm ℂ (CompletedTensor E F) :=
  completedGauge (Projective.continuous_projective hp hq)

theorem continuous_tensorGauge {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (tensorGauge hp hq) :=
  continuous_completedGauge _

theorem tensorGauge_pure {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q) (x y) :
    tensorGauge hp hq (pureTensor x y) ≤ p x * q y := by
  rw [tensorGauge, pureTensor, completedGauge_coe]
  exact projective_tmul _ _ _ _

theorem extend_tensor_pair (B : Pairing (Projective E F) (Projective U V))
    {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {s : Seminorm ℂ V}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y u v, ‖B (Projective.elementary x y) (Projective.elementary u v)‖ ≤
      C * (p x * q y) * (r u * s v)) :
    ∃ T : Pairing (CompletedTensor E F) (CompletedTensor U V),
      (∀ (z : Projective E F) (w : Projective U V), T z w = B z w) ∧
      (∀ z w, ‖T z w‖ ≤ C * tensorGauge hp hq z * tensorGauge hr hs w) ∧
      Continuous fun a : CompletedTensor E F × CompletedTensor U V ↦ T a.1 a.2 :=
  extend_pairing _ (Projective.continuous_projective hp hq)
    (Projective.continuous_projective hr hs) (tensor_bound B hc h)

end BMSZ.Analysis
