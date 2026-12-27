import CombUnipotent.Analysis.SchwartzSum

/-! # Preserving product measure when grouping the two phase spaces -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel OpenCell.Frechet FourierTransform
open scoped InnerProductSpace
attribute [local instance] schwartz_poly CompletedTensor.polynormable
  CompletedTensor.first_countable

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

section
variable {A B C D : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
  [SFinite (volume : Measure A)] [SFinite (volume : Measure B)] [SFinite (volume : Measure C)]
  [SFinite (volume : Measure D)]

theorem switch_three :
    MeasurePreserving (fun x : B × C × D ↦ (x.2.1,x.1,x.2.2)) := by
  have h₁ := (volume_preserving_prodAssoc (α₁ := B) (β₁ := C) (γ₁ := D)).symm
  have h₂ := (Measure.measurePreserving_swap (μ := (volume : Measure B))
    (ν := (volume : Measure C))).prod (MeasurePreserving.id (volume : Measure D))
  have h₃ := volume_preserving_prodAssoc (α₁ := C) (β₁ := B) (γ₁ := D)
  exact h₃.comp (h₂.comp h₁)

theorem switch_four :
    MeasurePreserving (fun x : (A × B) × C × D ↦ ((x.1.1,x.2.1),(x.1.2,x.2.2))) := by
  have h₁ := volume_preserving_prodAssoc (α₁ := A) (β₁ := B) (γ₁ := C × D)
  have h₂ := (MeasurePreserving.id (volume : Measure A)).prod
    (switch_three (B := B) (C := C) (D := D))
  have h₃ := (volume_preserving_prodAssoc (α₁ := A) (β₁ := C) (γ₁ := B × D)).symm
  exact h₃.comp (h₂.comp h₁)

end

def groupPhase : (SumSpace X Y × SumSpace X Y) ≃ᵐ (X × X) × (Y × Y) where
  toFun p := (xpart p,ypart p)
  invFun q := (WithLp.toLp 2 (q.1.1,q.2.1),WithLp.toLp 2 (q.1.2,q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ X Y
    have h₁ : Continuous (fun p : SumSpace X Y × SumSpace X Y ↦ e p.1) :=
      e.continuous.comp continuous_fst
    have h₂ : Continuous (fun p : SumSpace X Y × SumSpace X Y ↦ e p.2) :=
      e.continuous.comp continuous_snd
    exact ((h₁.fst.prodMk h₂.fst).prodMk (h₁.snd.prodMk h₂.snd)).measurable
  measurable_invFun := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm
    have h : Continuous (fun q : (X × X) × Y × Y ↦
        (e (q.1.1,q.2.1),e (q.1.2,q.2.2))) := by fun_prop
    exact h.measurable

theorem group_volume :
    MeasurePreserving (groupPhase (X := X) (Y := Y)) := by
  have h := WithLp.volume_preserving_ofLp X Y
  exact switch_four.comp (h.prod h)

theorem phase_integral {F : (X × X) × (Y × Y) → ℂ}
    (hi : Integrable fun z ↦ F (xpart z,ypart z)) :
    (∫ z, F (xpart z,ypart z)) = ∫ a, ∫ b, F (a,b) := by
  have h := group_volume (X := X) (Y := Y)
  have he := h.integrable_comp_emb groupPhase.measurableEmbedding (g := F)
  exact (h.integral_comp groupPhase.measurableEmbedding F).trans (integral_prod F (he.mp hi))

end BMSZ.Analysis.Heisenberg.Kernel
