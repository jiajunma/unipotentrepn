import CombUnipotent.Theory.GoodIntegralFullVector
import CombUnipotent.Theory.GoodIntegralFamilySources

/-! # A single member of the family gives a signed representative -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace GoodIntegral.FullBound
open WavefrontRow

variable {A : Stage} {U R : InductionStep.ClassicalGroup} {s : Kind}
    {xs : DualPart} {q : Signs} {i k : Cases s xs}
    (T : Weak.Diagrams A.toClassicalGroup U R s xs q i) (c : T.family.Coordinates k)
    {B : Smooth A} {ψ : c.frame.native.large →* ℂ}
    (e : (assignment (T.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has B.π A.cycle)

/-- One member suffices even if the registered family also contains
parameters other than the natural ones. -/
theorem signed (D : LocalData) (r : Result B) {ι : Type} (d : InducedFamily T c ι)
    (sv : (d.parabolic T c e).SchmidVilonen) (eq : WavefrontEquation (d.parabolic T c e))
    (j : ι) (w : VectorSection c ψ B.π (d.Y j))
    (h : Controlled (T.phase i).target (doubledOrbit s xs (q.1+q.2)) (d.Y j).τ) :
    RepresentativeSign T c D B ψ := by
  let : UniformSpace B.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup B.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B.E := r.complete
  let S : ClassicalGroup.Sections A.toClassicalGroup := ⟨B.E,B.π⟩
  have : SeparatingDual ℂ (d.Y j).X := Moment.separating
  let p := d.pair T c e j
  have b : InductionBound (model T c p) := fun _ _ ↦ h.on_good _ _ (d.good j)
  have a := (comparisons_iff _).mpr ⟨b,d.equation T c e j eq⟩
  exact ⟨S,d.Y j,p,.proved (d.at_index T c e j sv) a,⟨w⟩,false,
    ContinuousLinearEquiv.refl ℂ B.E,fun _ _ ↦ (one_smul ℂ _).symm⟩

end GoodIntegral.FullBound
end BMSZ.Theory
