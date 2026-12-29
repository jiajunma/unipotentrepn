import CombUnipotent.Analysis.NativeRallisDenseGenerated

/-! # Identification of compact finite vectors and a criterion for a full comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

namespace Sections

variable {U : ClassicalGroup} {J : Type} [Fintype J] {Y : J → Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X]

def WholeGenerated (L : Sections U) : Prop :=
  QuotientDual.Generated U.dg (Rapid U.dg (RadialGrowth.weight U.native.coord))
    L.τ (FiniteOrbit U.native.K.subtype L.τ)

def DenseComparison [TopologicalSpace X] [IsTopologicalAddGroup X]
    (t : U.G → X →L[ℂ] X) (Y : J → Sections U) : Prop :=
  ∃ (d : X →L[ℂ] (∀ j, (Y j).X)) (π : U.G →* X →L[ℂ] X), ⇑π = t ∧
    Function.Injective d ∧ DenseRange d ∧
    (∀ g x, d (t g x) = Globalization.sumAction (fun j ↦ (Y j).τ) g (d x)) ∧
    (∃ e : finiteSpace U.native.K.subtype π ≃ₗ[ℂ]
        finiteSpace U.native.K.subtype (Globalization.sumAction (fun j ↦ (Y j).τ)),
      ∀ x, (e x).val = d x.val) ∧
    ((∀ j, (Y j).WholeGenerated) → ∃ e : X ≃L[ℂ] (∀ j, (Y j).X), e.toContinuousLinearMap = d)

variable [UniformSpace X] [IsUniformAddGroup X] [FirstCountableTopology X]
    [CompleteSpace X] [PolynormableSpace ℂ X]
    {t : U.G → X →L[ℂ] X} {d : X →L[ℂ] (∀ j, (Y j).X)}

theorem dense_comparison (Q : ∀ j, (Y j).Dual) (hc : ∀ x, Continuous fun g ↦ t g x)
    (hm : Moderate (RadialGrowth.weight U.native.coord) t)
    (hi : Function.Injective d) (hd : DenseRange d)
    (he : ∀ g x, d (t g x) = Globalization.sumAction (fun j ↦ (Y j).τ) g (d x)) :
    DenseComparison t Y := by
  let := fun j ↦ (Q j).add
  let := fun j ↦ (Q j).mod
  let := fun j ↦ (Q j).top
  let r := Globalization.sumAction (fun j ↦ (Y j).τ)
  have c := CompactSource.sum (fun j ↦ (Q j).compact)
  have hcont : Continuous fun k ↦ (U.native.K.subtype k)⁻¹ := continuous_subtypeVal.inv
  have ha : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t
      {κ | Continuous κ} := accepts_compact fun x ↦ (hc x).comp hcont
  obtain ⟨π,hπ,e,hf⟩ := compact_equivalence (r := r) hi he c ha hd
  refine ⟨d,π,hπ,hi,hd,he,⟨e,hf⟩,fun hg ↦ ?_⟩
  have := U.σfinite
  have := T2Space.of_injective_continuous hi d.continuous
  have ho := onto_of_generation he (accepts_rapid hc hm) (contains_finite he c ha hd) hg
  exact RallisRange.topological (CW.Frechet.of_complete _) (CW.Frechet.of_complete _) d ⟨hi,ho⟩

end Sections
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
