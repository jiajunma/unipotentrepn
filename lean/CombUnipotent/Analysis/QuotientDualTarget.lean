import CombUnipotent.Analysis.QuotientDualCW
import CombUnipotent.Analysis.PositiveRealRight
import CombUnipotent.Analysis.TensorQuotientSpace
import CombUnipotent.Analysis.HeisenbergChart

/-! # From coefficient translations to paired quotient actions -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

namespace Move
variable {H G F V : Type*} [Group H]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {B : H × G → Pairing F V} {e : H} (M : Move B e)

/-- A coefficient translation does not assert the action laws on the first factor. -/
structure Laws : Prop where
  one : ∀ y, M.left 1 y = y
  mul : ∀ h k y, M.left (h*k) y = M.left h (M.left k y)

variable [IsTopologicalAddGroup F]

def target (h : M.Laws) : Positive.Target H (fun g ↦ B (e,g)) where
  act := ⟨⟨M.left,ContinuousLinearMap.ext h.one⟩,fun g k ↦ ContinuousLinearMap.ext (h.mul g k)⟩
  dual g := M.right g⁻¹
  covariant g a y v := by
    change B (e,a) (M.left g y) (M.right g⁻¹ v) = B (e,a) y v
    rw [← M.second,M.first,← h.mul,inv_mul_cancel,h.one]

end Move

theorem Heisenberg.Oscillator.move_laws {H G : Type*} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] {l : ℕ}
    (W : Heisenberg.Oscillator (H × G) l) : W.move.Laws where
  one := W.one
  mul h k y := by
    change (W.atPoint (h*k,1)).op y = (W.atPoint (h,1)).op ((W.atPoint (k,1)).op y)
    rw [← W.mul]
    simp

namespace QuotientDual
variable {H G E F U V : Type*} [Group H] [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V} {C : ℝ}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  (T : Positive.Target H B) (I : MatrixIntegral dg A B p q C)
  {n : ℕ} {t : H → Coord n} {α : Type*} {Ξ : Coord n → ℝ} {c η : ℝ}

theorem paired : Paired (T.onQuotient I) (T.onRight I) (Pairing.reduce I.form) :=
  ⟨Pairing.continuous_reduce I.continuous_form,Pairing.reduce_left _,
    Pairing.reduce_right _,T.reduced_adjoint I⟩

theorem quotient_bound_iff (d : RadialPolynomial.Geometry t α) (hΞ : ∀ a, 0 < Ξ a) :
    Bounded d c η Ξ (T.onQuotient I) (Pairing.reduce I.form) ↔
      Nonempty (ReducedBound I.form (T.onTensor E) t c η Ξ) :=
  bounded_iff d hΞ (T.onQuotient_mk I) (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)

attribute [local instance] CompletedTensor.polynormable

/-- A sharp assertion for the reduced form and for every canonical
contragredient of the left quotient with the stated CW inputs. -/
def Sharp (d : RadialPolynomial.Geometry t α) (c η : ℝ) (Ξ : Coord n → ℝ) : Prop :=
  IsGreatest {z : ℝ | Bounded d c z Ξ (T.onQuotient I) (Pairing.reduce I.form)} η ∧
  ∀ [MeasurableSpace H] [FirstCountableTopology (CompletedTensor U V)]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W]
    [IsUniformAddGroup W] [ContinuousSMul ℂ W] [CompleteSpace W] [FirstCountableTopology W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [LocallyConvexSpace ℝ W]
    {ρ : H →* (W →L[ℂ] W)} {J : Pairing (CompletedTensor E F ⧸ I.form.ker) W}
    {μ : Measure H} {test : Set (H → ℂ)},
    CW (T.onQuotient I) (T.onRight I) ρ J μ test →
      IsGreatest {z : ℝ | Bounded d c z Ξ (T.onQuotient I) J} η

theorem sharp_iff (d : RadialPolynomial.Geometry t α) (hΞ : ∀ a, 0 < Ξ a) :
    Sharp T I d c η Ξ ↔
      IsGreatest {z : ℝ | Nonempty (ReducedBound I.form (T.onTensor E) t c z Ξ)} η := by
  have he : IsGreatest {z : ℝ | Bounded d c z Ξ (T.onQuotient I) (Pairing.reduce I.form)} η ↔
      IsGreatest {z : ℝ | Nonempty (ReducedBound I.form (T.onTensor E) t c z Ξ)} η := by
    simp_rw [quotient_bound_iff T I d hΞ]
  refine ⟨fun h ↦ he.mp h.1,fun h ↦ ⟨he.mpr h,?_⟩⟩
  intro _ _ W _ _ _ _ _ _ _ _ _ _ ρ J μ test X
  exact (X.greatest_iff (paired T I) (T.onQuotient_mk I) d hΞ).mpr h

end QuotientDual
end BMSZ.Analysis
