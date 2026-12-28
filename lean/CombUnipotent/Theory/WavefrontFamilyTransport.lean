import CombUnipotent.Theory.WavefrontFamilyValue
import CombUnipotent.Theory.WavefrontFamilyFrame

/-! # Transporting an induction frame to another section realization -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {D : LocalData} {U : InductionStep.ClassicalGroup} {P : Submodule ℂ U.V}
  {ys : DualPart} {Y N : ClassicalGroup.Sections U}

/-- Compose the given map of smooth representations with a
surjective map to the required section model. -/
theorem FrameOn.quotient (f : FrameOn D P ys Y) (q : Y.X →L[ℂ] N.X)
    (h : Function.Surjective q) (e : ∀ g x, q (Y.τ g x) = N.τ g (q x)) :
    FrameOn D P ys N := by
  cases f with
  | frame r hr hl hc S v hv he =>
    refine .frame r hr hl hc N (q.comp v) (h.comp hv) (fun g x ↦ ?_)
    change q (v (r.X.π g x)) = N.τ g (q (v x))
    rw [he,e]

variable {A R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {z : Signs}
  {F : A.Family U R s xs z} {k : Cases s xs} {u : F.Coordinates k}
  {ψ : u.frame.native.large →* ℂ}
  {X X' : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [T2Space X]
  [AddCommGroup X'] [Module ℂ X'] [TopologicalSpace X'] [T2Space X']
  {π : A.G →* (X →L[ℂ] X)} {π' : A.G →* (X' →L[ℂ] X')}

theorem FrameOn.identify (f : FrameOn D P ys Y)
    (a : VectorSection u ψ π Y) (b : VectorSection u ψ π' N)
    (q : X ≃L[ℂ] X') (e : ∀ g x, q (π g x) = π' g (q x)) : FrameOn D P ys N := by
  obtain ⟨v,_,hv⟩ := a.identify b q e
  exact f.quotient v.toContinuousLinearMap v.surjective hv

end WavefrontRow
end BMSZ.Theory
