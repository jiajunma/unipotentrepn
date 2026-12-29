import CombUnipotent.LeviExtension.SectionBound
import CombUnipotent.Theory.WavefrontFamilyFrame

/-! # The scalar Levi locus in the saturation of a middle support -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

open BMSZ.Orbit.Levi
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {ys : DualPart}
  (hp : Isotropic C P) (e : W ≃ₗ[ℂ] middle C P) (B : Set (Module.End ℂ W))
  {Y : Module.End ℂ W}
/-- Once a single point of the desired column type occurs in the
middle support, its full Levi conjugates already give the whole
prescribed two-block locus. -/
theorem middle_locus (hY : Y ∈ B) (hc : HasColumns Y ys)
    (hg : e.conj Y ∈ hp.adapted.space.g) {T S : Module.End ℂ V}
    (hT : T ∈ Levi.locus C P ys [finrank ℂ P]) (hs : FullOrbit C T S) :
    S ∈ Weak.saturation hp e B := by
  refine ⟨Y,hY,T,?_,hs⟩
  rwa [hp.fullSet_eq (zero_columns rfl) hg (hc.conj e)]

/-- The special saturation is needed in type D*. Its inclusion in
the full saturation suffices here. -/
theorem induced_subset (s : Kind) (hY : Y ∈ B) (hc : HasColumns Y ys)
    (hg : e.conj Y ∈ hp.adapted.space.g) :
    Counting.inducedVariety C s P ys [finrank ℂ P] ⊆
      @closure _ (Zariski.topology (Module.End ℂ V)) (Weak.saturation hp e B) := by
  let := Zariski.topology (Module.End ℂ V)
  unfold Counting.inducedVariety
  split
  · apply closure_mono
    rintro S ⟨T,ht,g,hg',_,he⟩
    exact middle_locus hp e B hY hc hg ht ⟨g,hg',he⟩
  · apply closure_mono
    rintro _ ⟨T,ht,g,hg',rfl⟩
    exact middle_locus hp e B hY hc hg ht ⟨g,hg',fun x ↦ by simp⟩

end BMSZ.Theory.LeviExtension
