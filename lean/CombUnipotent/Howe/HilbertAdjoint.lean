import CombUnipotent.Howe.HilbertAction
import CombUnipotent.Howe.HilbertMixed

/-!
# The inverse adjoint on the given Hilbert completion

The pairing fixes the action on the dense image of the contragredient.
The bound for this action uses the cost at the inverse.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.OpenCell.Closure RallisRange.SourceNorms
open scoped Classical InnerProductSpace

variable {G Q : Type} [Group G] [NormedAddCommGroup Q]
  [InnerProductSpace ℂ Q] [CompleteSpace Q]
  (U : G →* (Q →L[ℂ] Q))

def inverseAdjoint : G →* (Q →L[ℂ] Q) where
  toFun g := ContinuousLinearMap.adjoint (U g⁻¹)
  map_one' := by rw [inv_one,map_one,ContinuousLinearMap.adjoint_one]
  map_mul' g k := by
    rw [mul_inv_rev,map_mul]
    exact ContinuousLinearMap.adjoint_comp (U k⁻¹) (U g⁻¹)

theorem adjoint_form (g : G) (y x : Q) :
    ⟪inverseAdjoint U g y,x⟫_ℂ = ⟪y,U g⁻¹ x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem adjoint_norm (g : G) : ‖inverseAdjoint U g‖ = ‖U g⁻¹‖ :=
  ContinuousLinearMap.adjoint.norm_map _

theorem involution : inverseAdjoint (inverseAdjoint U) = U := by
  ext g x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_form,← inner_conj_symm,adjoint_form,inv_inv,inner_conj_symm]

variable {S : ClassicalGroup} {d : S.CoverData}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (V →L[ℂ] V)} {B : Pairing E V}
  (b : Contragredient d π σ B) {j : E →L[ℂ] Q}
  (hi : Function.Injective j) (hd : DenseRange j) (hc : ExactCost π (normA j))

open Prescribed

theorem adjoint_exponent (m : ℕ) (h : ∀ g x, ‖j (π g x)‖ ≤ (factor S g)^m * ‖j x‖)
    (g : S.G) : ‖inverseAdjoint (action hd hc) g‖ ≤ (factor S g⁻¹)^m := by
  rw [adjoint_norm]
  exact exponent hd hc m h _

theorem adjoint_dual (g : S.G) (y : V) :
    inverseAdjoint (action hd hc) g (dual b hi hd hc y) = dual b hi hd hc (σ g y) := by
  apply ext_inner_right ℂ
  intro z
  refine hd.induction_on z ?_ (fun x ↦ ?_)
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  rw [adjoint_form,extends_action hd hc,← form b hi hd hc,← form b hi hd hc,b.pairing.adjoint]

end BMSZ.Howe.HilbertOrbit
