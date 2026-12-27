import CombUnipotent.Analysis.QuaternionAxes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The product normalization in the two polarizations -/

noncomputable section
namespace BMSZ.Analysis.QuaternionAxes
open Heisenberg MeasureTheory
open scoped InnerProductSpace

def glue : Coord 4 × Coord 4 ≃ᵐ Coord 8 :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)

theorem volume_glue : MeasurePreserving glue :=
  (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ ℝ))

theorem pack_volume : MeasurePreserving pack volume volume := by
  have h : MeasurePreserving (@WithLp.ofLp 2 (Fin 4 → ℝ)) :=
    PiLp.volume_preserving_ofLp _
  have he : (pack : V → Coord 8) = glue ∘ Prod.map WithLp.ofLp WithLp.ofLp := by
    funext z i
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := 4) (n := 4)).surjective i
    simp only [Function.comp_apply,glue,MeasurableEquiv.trans_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]
    cases i with
    | inl i => exact pack_left z i
    | inr i => exact pack_right z i
  rw [he]
  exact volume_glue.comp (h.prod h)

theorem bar_norm (x : Block) : ‖bar x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,bar_inner,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def barIsometry : Block ≃ₗᵢ[ℝ] Block := ⟨bar.toLinearEquiv,bar_norm⟩

theorem bar_volume : MeasurePreserving bar volume volume :=
  barIsometry.measurePreserving

end BMSZ.Analysis.QuaternionAxes
