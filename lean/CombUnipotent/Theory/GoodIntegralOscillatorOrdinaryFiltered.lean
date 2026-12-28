import CombUnipotent.Theory.GoodIntegralOscillatorOrdinarySimple
import CombUnipotent.Analysis.IntegralFockBaire

/-! # Ordinary finiteness from good filtrations on the native matrix group -/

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


namespace OrdinaryPair
open GoodCoinvariant
open InducedUnitary (operators)
open Analysis.SectionTen.Moment
attribute [local instance] dk_inv
variable {S R : ClassicalGroup} (W : OscillatorChoice.Standard R S)

/-- Good filtrations refer to the actual infinitesimal operators of the
given group, using the given cover and compact subgroup. -/
def Filtered (r : R.CoverData) (Y : Theory.Action R.G) : Prop :=
  ∃ F : Layers R.V Y.V,
    Layers.Good (R.native.paths r.finite) R.native.K.subtype (operators Y) F

theorem length (f : Filtered W.cover (full W)) : ACC (residual W.Ω) := by
  obtain ⟨F,h⟩ := f
  change Layers.Good _ _ (residual W.Ω) F at h
  exact InductionStep.noetherian (dk := R.dk) h (inverse_compact W.Ω)
    R.native.separates (complete W.Ω)

theorem finite (f : Filtered W.cover (full W)) :
    IrreducibleMultiplicity R.native.K.subtype (residual W.Ω) := by
  obtain ⟨F,h⟩ := f
  change Layers.Good _ _ (residual W.Ω) F at h
  exact h.multiplicity (complete W.Ω)

theorem quotient_filtered (f : Filtered W.cover (full W))
    (Y : Theory.Action R.G) (q : (full W).Quotient Y) : Filtered W.cover Y := by
  obtain ⟨F,h⟩ := f
  change Layers.Good _ _ (residual W.Ω) F at h
  obtain ⟨t,ht,hs,ho⟩ := q
  change Space W.Ω →L[ℂ] Y.V at t
  change Function.Surjective t at hs
  change IsOpenMap t at ho
  let : UniformSpace (Space W.Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space W.Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space W.Ω) := complete W.Ω
  have ht' : ∀ g x, t (residual W.Ω g x) = operators Y g (t x) := ht
  have := separating (X := Space W.Ω)
  have : SeparatingDual ℂ Y.V := by
    have := separating_quotient t.isClosed_ker
    let e := (t.toLinearMap.quotKerEquivOfSurjective hs).symm
    have he : Continuous e := by
      rw [(ho.isQuotientMap t.continuous hs).continuous_iff]
      have hq : e ∘ t = t.ker.mkQL :=
        funext (t.toLinearMap.quotKerEquivOfSurjective_symm_apply hs)
      rw [hq]
      exact t.ker.mkQL.continuous
    refine ⟨fun y hy ↦ ?_⟩
    have hy' : e y ≠ 0 := fun hz ↦ hy (e.injective (hz.trans (map_zero e).symm))
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hy'
    exact ⟨L.comp ⟨e.toLinearMap,he⟩,hL⟩
  have ha := accepts_compact (dk := R.dk) (i := fun k ↦ (R.native.K.subtype k)⁻¹)
    (inverse_compact W.Ω)
  obtain ⟨G,hG,_⟩ := h.image (inverse_compact W.Ω) ha t hs ht'
  exact ⟨G,hG⟩

end OrdinaryPair
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
