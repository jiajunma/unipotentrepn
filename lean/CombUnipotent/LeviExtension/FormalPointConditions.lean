import CombUnipotent.LeviExtension.FormalPointChart
import CombUnipotent.LeviExtension.FormalPointOrigin
import CombUnipotent.LeviExtension.FormalPointTime
import CombUnipotent.LeviExtension.FormalPointCentral
import CombUnipotent.LeviExtension.FormalPointProjection
import CombUnipotent.LeviExtension.FormalPointRestriction
import CombUnipotent.LeviExtension.FormalPointEntry
import CombUnipotent.LeviExtension.FormalPointRead

/-! # Construct a transverse chart character from a displacement tensor with zero projected coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X Y S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    {ι α : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct a transverse chart character from a displacement tensor with zero projected coordinates. -/
theorem formal_point_conditions
    (U : Submodule ℂ X) (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (p : ↥U × ℂ →ₗ[ℂ] Y) (w : Y ≃ₗ[ℂ] (α → ℂ))
    (W : α → MvPolynomial ι ℂ) (hW : linear_model b w p W)
    (hp : p (0, 1) = 0)
    (a : S →ₐ[ℂ] ℂ) (u : S →ₐ[ℂ] R) (D : S ⊗[ℂ] ↥U) (z : S)
    (hD : a.toLinearMap.rTensor ↥U D = 0) (hz : a z = 0)
    (hw : ∀ i, read ((LinearMap.proj i).comp w.toLinearMap)
      ((p.comp (LinearMap.inl ℂ ↥U ℂ)).lTensor S D) = 0) :
    ∃ q : MvPolynomial ι ℂ →ₐ[ℂ] S,
      (∀ i, a (q (MvPolynomial.X i)) = 0) ∧
      q (matrixChartPolynomial b (matrixChartEntry U none)) = z ∧
      (∀ i, q (W i) = 0) ∧
      ∀ l : Dual ℂ X, u (q (matrixChartPolynomial b (matrixChartEntry U (some l)))) =
        read l (u.toLinearMap.rTensor X (U.subtype.lTensor S D)) := by
  let t := (LinearMap.inl ℂ ↥U ℂ).lTensor S D +
    (z ⊗ₜ[ℂ] ((0 : ↥U), (1 : ℂ)))
  obtain ⟨q, hq⟩ := formal_point_chart b t
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact formal_point_origin (b := b) (t := t) q hq a
      (by
        simpa only [t] using
          (formal_point_central (U := U) (D := D) (z := z) a hD hz))
  · rw [hq]
    simpa only [t] using
      (formal_point_time (U := U) (D := D) (z := z))
  · intro i
    rw [formal_point_projection (b := b) (t := t) (w := w) (p := p)
      (W := W) (q := q) hW hq i]
    have hpt : p.lTensor S t =
        (p.comp (LinearMap.inl ℂ ↥U ℂ)).lTensor S D := by
      dsimp only [t]
      rw [map_add, formal_point_restriction U p D,
        LinearMap.lTensor_tmul, hp, TensorProduct.tmul_zero, add_zero]
    rw [hpt, hw i]
  · intro l
    rw [hq]
    rw [formal_point_entry (U := U) (D := D) (z := z) l]
    exact formal_point_read (t := U.subtype.lTensor S D) u l

end BMSZ.Theory.LeviExtension.Effective
