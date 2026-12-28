import CombUnipotent.Theory.WavefrontGermConstant
import CombUnipotent.Theory.WavefrontGermScope

/-! # A parabolic test system indexed by exactly the pairs used in induction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (d : TraceTests u) {I : Type} (π : I → Action (Levi u)) (ρ : I → Action U.G)

def TraceTests.parabolic : CharacterSpace.Parabolic (Levi u) U.G where
  source := d.source
  target := d.target
  K := U.native.K
  N := u.frame.native.par.N
  dk := U.dk
  dn := d.dn
  embed := (Levi u).subtype
  modulus := delta u
  positive := delta_pos u
  constantTerm := d.constant u
  integral _ _ := rfl
  models := Set.range (fun i ↦ (π i,ρ i))

theorem TraceTests.model (i : I) :
    (π i,ρ i) ∈ (d.parabolic u π ρ).models :=
  ⟨i,rfl⟩

theorem TraceTests.formula_iff :
    (d.parabolic u π ρ).Formula ↔
      ∀ i, ∀ f : d.target.test, d.target.trace (ρ i) f =
        d.source.trace (π i) (d.constant u f) := by
  refine ⟨fun h i ↦ h _ _ (d.model u π ρ i),?_⟩
  rintro h X Y ⟨i,he⟩ f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact h i f

end BMSZ.Theory.WavefrontRow.Incidence.Germs
