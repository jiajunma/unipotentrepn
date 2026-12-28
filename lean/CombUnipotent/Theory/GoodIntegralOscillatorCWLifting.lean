import CombUnipotent.Theory.GoodIntegralOscillatorCWAverage

/-! # Compact-finite vectors in the closure of a morphism already lift -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

attribute [local instance] dk_inv
variable (hx : ModuleOf R π) (hy : ModuleOf R σ)

include hx hy in
theorem finite_lift (ha : Admissible R.dk R.native.K.subtype σ)
    (p : X →L[ℂ] Y) (he : ∀ g x, p (π g x) = σ g (p x))
    (y : Y) (hcl : y ∈ closure (Set.range p))
    (hf : FiniteOrbit R.native.K.subtype σ y) : y ∈ Set.range p := by
  have := hy.frechet.t2
  have := hy.frechet.poly
  have := Moment.separating (X := Y)
  obtain ⟨κ,hκ,hκ',hy'⟩ := reproduced_inverse
    (finite_reproduced R.dk R.native.K.subtype σ y (hy.compact y) hf)
  obtain ⟨S,hS,hv⟩ := ha κ hκ hκ'
  let N := S ⊓ p.range
  have : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le inf_le_left
  have hN : IsClosed (N : Set Y) := N.isClosed_of_finiteDimensional
  have := Moment.separating_quotient hN
  suffices y ∈ N from this.2
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let M := L.comp N.mkQL
  rw [map_zero]
  change M y = _
  rw [hy' M]
  apply closure_minimal _ (isClosed_eq (weak_average hy hκ M) continuous_const) hcl
  rintro _ ⟨x,rfl⟩
  obtain ⟨v,hv'⟩ := hx.accepts κ hκ x
  obtain ⟨w,hw,hw'⟩ := hv (p x)
  have h : w = p v := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro f
    change f w = (f.comp p) v
    rw [hv',hw']
    simp only [ContinuousLinearMap.comp_apply,he]
  change (∫ k, κ k * M (σ (R.native.K.subtype k)⁻¹ (p x)) ∂R.dk) = 0
  rw [← hw' M]
  have hw0 : N.mkQL w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨hw,⟨v,h.symm⟩⟩
  exact (congrArg L hw0).trans (map_zero _)

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
