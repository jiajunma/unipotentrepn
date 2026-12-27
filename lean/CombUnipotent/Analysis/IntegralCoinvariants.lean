import CombUnipotent.Analysis.TensorTransport
import Mathlib.MeasureTheory.Group.Integral

/-!
# The Haar pairing as a quotient of Hausdorff coinvariants

The invariant form is constructed by integration. The passage to
coinvariants uses the closure of the span of the group differences.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory Topology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

section Quotient

variable [IsTopologicalAddGroup E]

/-- The canonical quotient map is open for the given quotient topologies. -/
theorem quotient_projection {L R : Submodule ℂ E} (h : L ≤ R) :
    ∃ f : (E ⧸ L) →L[ℂ] (E ⧸ R), IsQuotientMap f ∧ IsOpenMap f ∧
      ∀ x, f (L.mkQ x) = R.mkQ x := by
  let f : (E ⧸ L) →ₗ[ℂ] (E ⧸ R) := L.liftQ R.mkQ (by rwa [R.ker_mkQ])
  have hc : Continuous f := L.isQuotientMap_mkQ.continuous_iff.mpr R.isQuotientMap_mkQ.continuous
  have hq : IsQuotientMap f :=
    IsQuotientMap.of_comp L.isQuotientMap_mkQ.continuous hc R.isQuotientMap_mkQ
  refine ⟨⟨f, hc⟩, hq, ?_, fun _ ↦ rfl⟩
  intro s hs
  have e : f '' s = R.mkQ '' (L.mkQ ⁻¹' s) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := L.mkQ_surjective x
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  change IsOpen (f '' s)
  rw [e]
  exact R.isOpenMap_mkQ _ (hs.preimage L.isQuotientMap_mkQ.continuous)

variable {H : Type*} [ContinuousConstSMul ℂ E]

/-- The closed relations defining the Hausdorff coinvariants. -/
def relations (ρ : H → E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {z | ∃ h x, ρ h x - x = z}).topologicalClosure

theorem coinvariant_kernel (B : Pairing E F)
    (hc : Continuous fun z : E × F ↦ B z.1 z.2) (ρ : H → E →L[ℂ] E)
    (hi : ∀ h x y, B (ρ h x) y = B x y) : relations ρ ≤ B.ker := by
  apply Submodule.topologicalClosure_minimal _ _ (Pairing.closed_kernel hc)
  rw [Submodule.span_le]
  rintro _ ⟨h, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.mpr (LinearMap.ext (hi h x))

end Quotient

namespace MatrixIntegral

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {dg : Measure G} {A : G → Pairing E U} {B : G → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dg A B P Q C)

/-- Right translation proves invariance in the first slot. -/
theorem left_invariant [dg.IsMulRightInvariant]
    (ρ : G → E →L[ℂ] E) (σ : G → F →L[ℂ] F)
    (hρ : ∀ g h x u, A g (ρ h x) u = A (g * h) x u)
    (hσ : ∀ g h y v, B g (σ h y) v = B (g * h) y v)
    (h : G) (z w) : I.form (CompletedTensor.map (ρ h) (σ h) z) w = I.form z w := by
  have he := tensor_transport I.form I.form I.continuous_form I.continuous_form
    (ρ h) (σ h) (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    (fun x y u v ↦ by
      simp only [I.formula, ContinuousLinearMap.id_apply, hρ, hσ]
      exact integral_mul_right_eq_self (μ := dg) (fun g ↦ A g x u * B g y v) h)
  rw [CompletedTensor.map_id] at he
  exact he z w

/-- The contragredient uses left translation by the inverse. -/
theorem right_invariant [dg.IsMulLeftInvariant]
    (ρ : G → U →L[ℂ] U) (σ : G → V →L[ℂ] V)
    (hρ : ∀ g h x u, A g x (ρ h u) = A (h⁻¹ * g) x u)
    (hσ : ∀ g h y v, B g y (σ h v) = B (h⁻¹ * g) y v)
    (h : G) (z w) : I.form z (CompletedTensor.map (ρ h) (σ h) w) = I.form z w := by
  have he := tensor_transport I.form I.form I.continuous_form I.continuous_form
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (ρ h) (σ h)
    (fun x y u v ↦ by
      simp only [I.formula, ContinuousLinearMap.id_apply, hρ, hσ]
      exact integral_mul_left_eq_self (μ := dg) (fun g ↦ A g x u * B g y v) h⁻¹)
  rw [CompletedTensor.map_id] at he
  exact he z w

/-- The quotient assertion of Proposition 6.12, also applicable to (7.3). -/
theorem coinvariant_quotient [dg.IsMulRightInvariant]
    (ρ : G → E →L[ℂ] E) (σ : G → F →L[ℂ] F)
    (hρ : ∀ g h x u, A g (ρ h x) u = A (g * h) x u)
    (hσ : ∀ g h y v, B g (σ h y) v = B (g * h) y v) :
    let R := relations fun g ↦ CompletedTensor.map (ρ g) (σ g)
    ∃ f : (CompletedTensor E F ⧸ R) →L[ℂ] (CompletedTensor E F ⧸ I.form.ker),
      IsQuotientMap f ∧ IsOpenMap f ∧ ∀ x, f (R.mkQ x) = I.form.ker.mkQ x :=
  quotient_projection (coinvariant_kernel I.form I.continuous_form _
    (I.left_invariant ρ σ hρ hσ))

end MatrixIntegral

end BMSZ.Analysis
