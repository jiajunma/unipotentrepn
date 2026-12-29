import CombUnipotent.LeviExtension.ReadingOnClosed
import CombUnipotent.Analysis.StarGenerationExact

/-! # Weak reading on the closure without a support bound on the target -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment.Cycle.Stabilizer.FamilyBounds OrbitFibre

variable {U : ClassicalGroup} (d : U.CoverData) (xs : DualPart)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {r : U.G →* (Y →L[ℂ] Y)} {a : SYD.Cycle}

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : U.G → X →L[ℂ] X} {p : X →L[ℂ] Y}

open StarExact

open MeasureTheory
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {D : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  {ρ : U.G → D →L[ℂ] D} {M : Pairing Y D}

/-- The given weak reading extends to the closure of an injective
intertwiner using the target differential and the compact source.
The whole target need not have a weak reading. -/
theorem closure_actual
    (hx : (Weak.actual d xs).has t a)
    (hr : ∀ y, Continuous fun g ↦ r g y)
    (b : Differential (U.native.paths d.finite) r)
    (c : CompactSource U.dk U.native.K.subtype r ρ M)
    (hk : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t {κ | Continuous κ})
    (hi : Function.Injective p) (he : ∀ g x, p (t g x) = r g (p x)) :
    ∃ m : ∀ g y, y ∈ p.range.topologicalClosure → r g y ∈ p.range.topologicalClosure,
      (Weak.actual d xs).has (restricted r p.range.topologicalClosure m) a := by
  let S := p.range.topologicalClosure
  have hc : IsClosed (S : Set Y) := p.range.isClosed_topologicalClosure
  have m (g : U.G) (y : Y) (hy : y ∈ S) : r g y ∈ S := by
    have hm : Set.MapsTo (r g) (Set.range p) (Set.range p) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,he g x⟩
    exact hm.closure (r g).continuous hy
  let e := p.codRestrict S fun x ↦ p.range.le_topologicalClosure ⟨x,rfl⟩
  have hi' : Function.Injective e := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have he' (g x) : e (t g x) = restricted r S m g (e x) := Subtype.ext (he g x)
  have lift (z : S) (hz : FiniteOrbit U.native.K.subtype (restricted r S m) z) :
      z ∈ Set.range e := by
    have ho := Layers.orbit_of_sub m hz
    have cont : Continuous fun k ↦ r (U.native.K.subtype k) z.val :=
      (hr z.val).comp continuous_subtypeVal
    obtain ⟨x,h⟩ := reproduced_mem_range c.paired c.finite hk c.weak he z.prop
      (reproduced_inverse (finite_reproduced U.dk _ r z.val cont ho))
    exact ⟨x,Subtype.ext h⟩
  have hs := (Weak.compact_admits (A := U) hr).subspace S hc m
  obtain ⟨t',v,rfl,hv,rfl⟩ := hx
  exact ⟨m,restricted r S m,v,rfl,⟨fun z ↦ (hr z.val).subtype_mk fun g ↦ m g _ z.prop,
    Weak.computes hv.2 hs (b.subspace hc m) hi' he' lift⟩,rfl⟩

end BMSZ.Theory.LeviExtension
