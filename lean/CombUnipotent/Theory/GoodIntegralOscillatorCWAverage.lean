import CombUnipotent.Theory.GoodIntegralOscillatorCWNative

/-! # Weak continuity of inverse compact averages -/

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

include hy in
theorem weak_average {κ : R.native.K → ℂ} (hk : Continuous κ)
    (L : Y →L[ℂ] ℂ) : Continuous fun x ↦
      ∫ k, κ k * L (σ (R.native.K.subtype k)⁻¹ x) ∂R.dk := by
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := hy.frechet
  have : BaireSpace Y := frechet_baire _
  let Φ (k : R.native.K) := κ k • L.comp (σ (R.native.K.subtype k)⁻¹)
  have hc (x : Y) : Continuous fun k ↦ Φ k x :=
    hk.mul (L.continuous.comp (hy.inverse x))
  exact OpenCell.Induction.Packing.continuous_integral (ds := R.dk)
    Φ (fun x ↦ (hc x).aestronglyMeasurable) (fun _ ↦ 1) (fun _ ↦ one_pos)
    (integrable_const _) (by
      intro x
      simp only [one_mul]
      exact (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous (hc x))

include hx in
theorem ModuleOf.admits : Moment.Layers.Admits R.dk R.native.K.subtype π :=
  ⟨inferInstance,hx.frechet.poly,hx.frechet.t2,hx.inverse,hx.accepts⟩

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
