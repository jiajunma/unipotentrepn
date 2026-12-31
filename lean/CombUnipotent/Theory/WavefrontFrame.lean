import CombUnipotent.Theory.WavefrontSupport

/-! # The scalar Levi block in a registered induction frame -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

section
variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {B : Type} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
  [IsTopologicalAddGroup Y] [SeparatingDual ℂ Y]
  {τ : U.G →* (B →L[ℂ] B)} {ρ : U.G →* (Y →L[ℂ] Y)}

/-- The matrix inclusion passes to the section realization under an
equivariant continuous surjection. This applies in particular to a
change of smooth picture. -/
theorem MatrixSupport.quotient (h : MatrixSupport Z u τ)
    (a : Layers.Admits U.dk U.native.K.subtype τ)
    (e : B →L[ℂ] Y) (he : Function.Surjective e)
    (hv : ∀ g b, e (τ g b) = ρ g (e b)) : MatrixSupport Z u ρ := by
  have := a.group
  have := a.dual
  obtain ⟨M,f,hM⟩ := h
  obtain ⟨N,g,t,ht⟩ := f.image a.strong a.average e he hv
  exact ⟨N,g,fun _ hN ↦ hM (Module.support_subset_of_surjective t ht hN)⟩

end

variable {A R : InductionStep.ClassicalGroup} {S : Stage} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A S.toClassicalGroup R s xs q i)
  (u : Z.family.Coordinates k) {D : LocalData} [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  (r : InductionFrame S) (hr : r ∈ D.inductionFrames S)
  (hp : r.P = u.split.flag)
  (hl : r.linear = [finrank ℂ u.split.flag])
  (hm : r.smaller = DualPart.momentDescent xs (q.1+q.2))

include hr hp hl hm

theorem matrix_of_frame : MatrixSupport Z u r.X.π := by
  obtain ⟨F,f,hF⟩ := hInducedSupport.out r hr
  rw [hp,hl,hm] at hF
  exact ⟨F,f,hF⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
  {ρ : S.G →* (Y →L[ℂ] Y)}

theorem matrix_on_sections
    (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (e : r.X.E →L[ℂ] Y) (he : Function.Surjective e)
    (hv : ∀ g b, e (r.X.π g b) = ρ g (e b)) : MatrixSupport Z u ρ := by
  let : UniformSpace r.X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup r.X.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace r.X.E := hc
  have : SeparatingDual ℂ Y := Moment.separating
  exact MatrixSupport.quotient Z u (matrix_of_frame Z u r hr hp hl hm)
    (Weak.compact_admits (A := S.toClassicalGroup) r.X.strong) e he hv

end WavefrontRow
end BMSZ.Theory
