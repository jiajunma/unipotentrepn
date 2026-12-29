import CombUnipotent.LeviExtension.UniformReading
import CombUnipotent.Analysis.IntegralCycleFamilyCompletionRestriction
import CombUnipotent.Analysis.IntegralCompareClosed

/-! # Transport to an invariant closed subspace without an ambient bound -/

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
  {t : U.G → X →L[ℂ] X} {p : X →L[ℂ] Y} {S : Submodule ℂ Y}

open StarExact

/-- Read the intersection filtration from the upper action when
the inclusion identifies the compact finite vectors. No orbit bound
or weak reading is imposed on the ambient space. -/
theorem reading_on_closed
    (hx : (Weak.actual d xs).has t a)
    (hg : InductionStep.Genuine U.native.defining r)
    (hr : ∀ y, Continuous fun g ↦ r g y)
    (hc : IsClosed (S : Set Y)) (hs : ∀ g y, y ∈ S → r g y ∈ S)
    (hi : Function.Injective p) (he : ∀ g x, p (t g x) = r g (p x))
    (hin : ∀ x, p x ∈ S)
    (hfin : ∀ y ∈ S, FiniteOrbit U.native.K.subtype r y → y ∈ Set.range p)
    {G : Layers U.V S}
    (hG : Layers.Good (U.native.paths d.finite) U.native.K.subtype (restricted r S hs) G) :
    (Moment.Cycle.orbitRanks U.space xs).reads G.Gr a := by
  have : IsUniformAddGroup S := .comap S.toAddSubgroup.subtype
  have : FirstCountableTopology S :=
    TopologicalSpace.firstCountableTopology_induced _ Y Subtype.val
  have : CompleteSpace S := hc.completeSpace_coe
  let e := p.codRestrict S hin
  have hi' : Function.Injective e := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have he' (g x) : e (t g x) = restricted r S hs g (e x) := Subtype.ext (he g x)
  have lift (z : S) (hz : FiniteOrbit U.native.K.subtype (restricted r S hs) z) :
      z ∈ Set.range e := by
    obtain ⟨x,h⟩ := hfin z z.prop (Layers.orbit_of_sub hs hz)
    exact ⟨x,Subtype.ext h⟩
  have gs : InductionStep.Genuine U.native.defining (restricted r S hs) :=
    fun h g he hg' y ↦ Subtype.ext (hg h g he hg' y.val)
  have rs (z : S) : Continuous fun g ↦ restricted r S hs g z :=
    (hr z.val).subtype_mk fun g ↦ hs g _ z.prop
  refine same_section_reading d xs gs rs ?_ hG
  obtain ⟨t',v,rfl,hv,rfl⟩ := hx
  exact ⟨restricted r S hs,v,rfl,⟨rs,Weak.computes hv.2 (Weak.compact_admits rs)
    hG.differential.choose hi' he' lift⟩,rfl⟩

end BMSZ.Theory.LeviExtension
