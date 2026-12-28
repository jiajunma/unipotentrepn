import CombUnipotent.Theory.WavefrontVectorMove

/-! # A common normalized induced model for the initial lines -/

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

  rowUniform conjugateUniform rowGroup

open Analysis.Symplectic

variable {A : Stage} (d : A.toClassicalGroup.CoverData) (h : A.sig.dim ≤ 1)

variable {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i k : Cases s xs} {Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i} {X : Smooth A}
  {u : Z.family.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {Y : Sections UG} {ys : DualPart} {p : Paint ys}

theorem scalar_model (hx : Series p X) (v : VectorSection u ψ X.π Y) :
    Nonempty (VectorSection u ψ (origin d h).τ (twisted Y (originSign A))) := by
  obtain ⟨e,he⟩ := origin_series d h hx
  refine ⟨(v.det (originSign A)).via e.symm ?_⟩
  intro g x
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]
  rfl

include d h in
theorem same_origin {X' : Smooth A} {ys' : DualPart} {p' : Paint ys'}
    (hx : Series p X) (hy : Series p' X') :
    ∃ e : X.E ≃L[ℂ] X'.E, ∀ g x, e (X.π g x) = X'.π g (e x) := by
  obtain ⟨f,hf⟩ := origin_series d h hx
  obtain ⟨l,hl⟩ := origin_series d h hy
  refine ⟨f.symm.trans l,fun g x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := f.surjective x
  have he : X.π g (f y) =
      choice A.toClassicalGroup (originSign A) g • f ((origin d h).τ g y) := by
    rw [hf,smul_smul,choice_square,one_smul]
  rw [he,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,map_smul,
    f.symm_apply_apply,f.symm_apply_apply,map_smul,hl,smul_smul,choice_square,one_smul]

include d h in
theorem same_induced_origin {X' : Smooth A} {ys' : DualPart} {p' : Paint ys'}
    {Y' : Sections UG} (hx : Series p X) (hy : Series p' X')
    (v : VectorSection u ψ X.π Y) (v' : VectorSection u ψ X'.π Y') :
    ∃ f : Y.X ≃L[ℂ] Y'.X, ∀ g x, f (Y.τ g x) = Y'.τ g (f x) := by
  obtain ⟨e,he⟩ := same_origin d h hx hy
  obtain ⟨f,_,hf⟩ := v.identify v' e he
  exact ⟨f,hf⟩

end BMSZ.Theory.WavefrontRow
