import CombUnipotent.Analysis.NativeRallisDenseGenerated

/-! # Finite vectors in each character summand -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds
open ClassicalGroup.RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

variable {U : ClassicalGroup} {J : Type} [Fintype J] {Y : J → Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [FirstCountableTopology X] [CompleteSpace X] [PolynormableSpace ℂ X]
    {t : U.G → X →L[ℂ] X}

/-- The projection from the dense upper sum onto a prescribed
character lifts every compact finite vector to one upstairs. -/
theorem lift_finite_section (Q : ∀ j, (Y j).Dual)
    (hc : ∀ x, Continuous fun g ↦ t g x)
    {d : X →L[ℂ] (∀ j, (Y j).X)} (hi : Function.Injective d) (hd : DenseRange d)
    (he : ∀ g x, d (t g x) = piAct (fun j a ↦ (Y j).τ a) g (d x))
    (j : J) (y : (Y j).X) (hy : FiniteOrbit U.native.K.subtype (Y j).τ y) :
    ∃ x, FiniteOrbit U.native.K.subtype t x ∧ d x j = y := by
  let := fun j ↦ (Q j).add
  let := fun j ↦ (Q j).mod
  let := fun j ↦ (Q j).top
  let r := Globalization.sumAction (fun j ↦ (Y j).τ)
  let e := ContinuousLinearMap.single ℂ (fun i ↦ (Y i).X) j
  have hi' (g : U.G) (v : (Y j).X) : e ((Y j).τ g v) = r g (e v) := by
    funext i
    change e ((Y j).τ g v) i = (Y i).τ g (e v i)
    simp only [e, ContinuousLinearMap.single_apply]
    by_cases h : i = j
    · subst i
      simp
    simp [h]
  have hy' := FiniteOrbit.map e hi' hy
  have hcont : Continuous fun k ↦ (U.native.K.subtype k)⁻¹ := continuous_subtypeVal.inv
  have ha : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t
      {κ | Continuous κ} := accepts_compact fun x ↦ (hc x).comp hcont
  obtain ⟨x,hx⟩ := contains_finite (r := r) he
    (CompactSource.sum fun j ↦ (Q j).compact) ha hd _ hy'
  refine ⟨x,finiteOrbit_reflect hi (r := r) he (by rw [hx]; exact hy'),?_⟩
  rw [hx]
  simp [e]

end BMSZ.Theory.LeviExtension
