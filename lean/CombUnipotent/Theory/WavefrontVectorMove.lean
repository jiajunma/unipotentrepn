import CombUnipotent.Theory.WavefrontOriginCharacter

/-! # Transporting a full vector section model to an isomorphic inducing action -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {E E' : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E']
  {π : A.G →* (E →L[ℂ] E)} {π' : A.G →* (E' →L[ℂ] E')}
  {Y : Sections U}

def VectorSection.via (S : VectorSection u ψ π Y) (e : E ≃L[ℂ] E') (he : ∀ g x, e (π g x) = π' g (e x)) :
    VectorSection u ψ π' Y where
  ev t := e.toContinuousLinearMap.comp (S.ev t)
  separate := fun x y h ↦ S.separate _ _ (fun t ↦ e.injective (h t))
  right g t y := congrArg e (S.right g t y)
  normalized x := (S.normalized x).map e.toContinuousLinearMap he
  full := by
    intro f hf
    have hb (g) (x) : e.symm (π' g x) = π g (e.symm x) := by
      apply e.injective
      rw [he,e.apply_symm_apply,e.apply_symm_apply]
    obtain ⟨x,hx⟩ := S.full _ (hf.map e.symm.toContinuousLinearMap hb)
    refine ⟨x,fun t ↦ ?_⟩
    change e (S.ev t x) = f t
    rw [hx]
    exact e.apply_symm_apply _

end BMSZ.Theory.WavefrontRow
