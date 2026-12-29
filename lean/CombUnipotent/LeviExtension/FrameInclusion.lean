import CombUnipotent.LeviExtension.MatrixInclusion

/-! # The full support inclusion on the actual section quotient -/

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

variable {S A : ClassicalGroup} {T : Stage} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams S T.toClassicalGroup A s xs q i)
  (u : Z.family.Coordinates k)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : S.G →* (X →L[ℂ] X)} {c : BMSZ.Orbit.SYD.Cycle}
  (r : InductionFrame T) (hs : r.SupportInduction)
  (hp : r.P = u.split.flag) (hl : r.linear = [finrank ℂ u.split.flag])
  (hm : r.smaller = DualPart.momentDescent xs (q.1+q.2))
  (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
  {Y : Sections T.toClassicalGroup}
  (e : r.X.E →L[ℂ] Y.X) (he : Function.Surjective e)
  (hv : ∀ g b, e (r.X.π g b) = Y.τ g (e b))

include hs hp hl hm hc he hv

/-- The classical support theorem for this particular frame suffices.
It concerns the smooth action before passage to the section quotient. -/
theorem frame_matrix : WavefrontRow.MatrixSupport Z u Y.τ := by
  let : UniformSpace r.X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup r.X.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace r.X.E := hc
  have : SeparatingDual ℂ Y.X := Moment.separating
  apply WavefrontRow.MatrixSupport.quotient Z u (τ := r.X.π) _
    (Weak.compact_admits (A := T.toClassicalGroup) r.X.strong) e he hv
  obtain ⟨F,f,hF⟩ := hs
  rw [hp,hl,hm] at hF
  exact ⟨F,f,hF⟩

/-- The full induction inclusion on the actual section action.
The residual orbit is required to occur in the source. -/
theorem inclusion_of_frame
    (w : (Weak.actual (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π c)
    (hn : c ≠ 0) :
    Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target π Y.τ := by
  have : SeparatingDual ℂ Y.X := Moment.separating
  exact inclusion_of_matrix Z u w hn (frame_matrix Z u r hs hp hl hm hc e he hv)

end BMSZ.Theory.LeviExtension
