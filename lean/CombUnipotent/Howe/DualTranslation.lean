import CombUnipotent.Howe.DualOrbital
import CombUnipotent.Howe.DiagonalTensor

/-!
# The translation law on the entire prequotient

Changing variables by left multiplication translates the test
function and the second vector together. Extend the identity
by continuity from pure tensors.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
open RallisRange.SourceNorms MeasureTheory BMSZ.Howe.Tensor

variable {A : ClassicalGroup} {E F : Type}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
    (J : Pairing E F) {B : Pairing E (CompletedTensor F (Tests A))}

theorem orbital_adjoint
    (hc : Continuous fun z : E × CompletedTensor F (Tests A) ↦ B z.1 z.2)
    (h : ∀ x y (f : Tests A), B x (pureTensor y f) =
      ∫ g, J (π g⁻¹ x) (σ g⁻¹ y) * f (matrixAction A g) ∂A.dg)
    (k : A.G) (x : E) (z : CompletedTensor F (Tests A)) :
    B x (diagonal σ (tests A) k z) = B (π k⁻¹ x) z := by
  refine CompletedTensor.induct (P := fun w ↦ B x (diagonal σ (tests A) k w) = B (π k⁻¹ x) w)
    z (isClosed_eq (hc.comp (continuous_const.prodMk (diagonal σ (tests A) k).continuous))
      (hc.comp (continuous_const.prodMk continuous_id))) ?_ ?_
  · intro y f
    rw [diagonal_pure,h,h,← integral_mul_left_eq_self
      (fun g ↦ J (π g⁻¹ x) (σ g⁻¹ (σ k y)) * tests A k f (matrixAction A g)) k]
    apply integral_congr_ae
    filter_upwards with g
    rw [tests_apply,inv_mul_cancel_left,mul_inv_rev,map_mul,map_mul]
    have he : σ k⁻¹ (σ k y) = y := by
      change (σ k⁻¹ * σ k) y = y
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    change J (π g⁻¹ (π k⁻¹ x)) (σ g⁻¹ (σ k⁻¹ (σ k y))) * f (matrixAction A g) = _
    rw [he]
  intro u v hu hv
  rw [map_add,map_add,map_add,hu,hv]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
