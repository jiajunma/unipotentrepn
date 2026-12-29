import CombUnipotent.Analysis.NativeRallisDenseSections

/-! # Sums of independent weak cycles for a dense section map -/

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
    {t : U.G → X →L[ℂ] X} {α : SYD.Cycle} {β : J → SYD.Cycle}
    {V : Type} [Fintype V] {r : Paths U.V U.G V} {xs : DualPart}
    {u : OrbitRanks U.V xs} {W : WeakAC.{0} U.G}

/-- For a dense injective map into a sum of normalized sections
the separate weak classes may differ between characters. -/
theorem sum_section_classes (Q : ∀ j, (Y j).Dual)
    (hA : W.Filtered r U.native.K.subtype u) (hx : W.has t α)
    (hy : ∀ j, W.has (Y j).τ (β j))
    (hc : ∀ x, Continuous fun g ↦ t g x)
    {d : X →L[ℂ] (∀ j, (Y j).X)} (hi : Function.Injective d) (hd : DenseRange d)
    (he : ∀ g x, d (t g x) = piAct (fun j a ↦ (Y j).τ a) g (d x)) :
    α = ∑ j, β j := by
  let := fun j ↦ (Q j).add
  let := fun j ↦ (Q j).mod
  let := fun j ↦ (Q j).top
  let R := Globalization.sumAction (fun j ↦ (Y j).τ)
  have hY : W.has R (∑ j, β j) := W.sum (t := fun j a ↦ (Y j).τ a) (a := β) hy
  have hcont : Continuous fun k ↦ (U.native.K.subtype k)⁻¹ := continuous_subtypeVal.inv
  have ha : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t
      {κ | Continuous κ} := accepts_compact fun x ↦ (hc x).comp hcont
  exact hA.eq_of_dense hx hY
    (CompactSource.sum fun j ↦ (Q j).compact) ha hi hd he

end BMSZ.Theory.LeviExtension
