import CombUnipotent.Analysis.IntegralCycleFamilyReading

/-! # From full bounds to the actual cycle theory of a diagram -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {G H : Type} [Group G] [Group H] {S A : ClassicalGroup} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {w : MarkedCycle}
  (J : Indexed (dualCover t) (orbitRanks S.space xs))
  {τ : S.native.K → H} (hτ : Covers (dualCover t) τ)
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)
  {C : InductionStep.Associated.{0} S.G}
  (hn : Normal (dualCover t) ν) (hc : Correction (dualCover t) ν) (e : Reads J hτ fS ν C)
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} (Ω : Oscillator (S.G × A.G) l)

open Fock.Analytic

theorem full_domain :
    Layers.Admits S.dk S.native.K.subtype (Symplectic.full Ω r) := by
  have hs (x : Lift Ω r) : Continuous fun k : S.native.K ↦ Symplectic.full Ω r k.val⁻¹ x :=
    full_strong r Ω continuous_subtypeVal.inv x
  have : IsClosed (differences Ω r : Set (CompletedTensor X (Model l))) :=
    StarExact.relations_closed (fun h ↦ CompletedTensor.map (r h) (Symplectic.source Ω h))
  have : T2Space (Lift Ω r) :=
    inferInstanceAs (T2Space (CompletedTensor X (Model l) ⧸ differences Ω r))
  exact ⟨inferInstance,inferInstance,this,hs,accepts_quotient
    (dk := S.dk) (Positive.Target.rel r (Symplectic.source Ω))
    (σ := Symplectic.full Ω r) (i := fun k : S.native.K ↦ k.val⁻¹) hs⟩

include hn hc e in
/-- Read the actual smooth cycle on its good filtration. -/
theorem upper (h : Dominated J hτ fS (Symplectic.full Ω r) ν w) :
    InductionStep.Upper C Ω r w := by
  obtain ⟨v,hv,hle⟩ := submark fS J hτ hn hc h
  exact ⟨v,v,e (full_strong r Ω continuous_id) (full_domain Ω) hv,le_rfl,hle⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {E : Pairing X Y} {P₁ : Seminorm ℂ (CompletedTensor X (Model l))}
  {P₂ : Seminorm ℂ (CompletedTensor Y (Model l))} {c : ℝ}
  (I : MatrixIntegral A.dg (Symplectic.coefficients r E) (fun a ↦ Ω.coeff (1,a)) P₁ P₂ c)

theorem quotient_domain :
    Layers.Admits S.dk S.native.K.subtype ((Symplectic.target Ω).onQuotient I) := by
  have hs (x : CompletedTensor X (Model l) ⧸ I.form.ker) :
      Continuous fun k : S.native.K ↦ (Symplectic.target Ω).onQuotient I k.val⁻¹ x :=
    (integral_strong Ω I x).comp continuous_subtypeVal.inv
  have : IsClosed (I.form.ker : Set (CompletedTensor X (Model l))) :=
    Pairing.closed_kernel I.continuous_form
  exact ⟨inferInstance,inferInstance,inferInstance,hs,accepts_quotient
    (dk := S.dk) I.form.ker (σ := (Symplectic.target Ω).onQuotient I)
      (i := fun k : S.native.K ↦ k.val⁻¹) hs⟩

include hn hc e in
/-- Uniqueness identifies the quotient marking in the test with the one read
from the surviving stabilizer lines. -/
theorem quotient_marked (h : Dominated J hτ fS (Symplectic.full Ω r) ν w)
    {p : MarkedCycle} (hp : C.has ((Symplectic.target Ω).onQuotient I) p) :
    Marked J hτ fS ((Symplectic.target Ω).onQuotient I) ν p := by
  obtain ⟨z,hz,_⟩ := submark fS J hτ hn hc (project J hτ fS Ω h I)
  have hz' := e (integral_strong Ω I) (quotient_domain Ω I) hz
  exact C.unique hz' hp ▸ hz

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
