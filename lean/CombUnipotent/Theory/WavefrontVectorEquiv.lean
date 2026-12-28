import CombUnipotent.Theory.WavefrontVector

/-! # Transport of the normalized vector sections by an intertwining map -/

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
  {Y Y' : Sections U} (S : VectorSection u ψ π Y) (T : VectorSection u ψ π' Y')

theorem Normalized.map {f : U.G → E} (q : Normalized u ψ π f)
    (e : E →L[ℂ] E') (he : ∀ g x, e (π g x) = π' g (e x)) :
    Normalized u ψ π' (fun y ↦ e (f y)) where
  smooth l n := q.smooth (l.comp e) n
  small t y := by rw [← map_smul,q.small]
  middle g y := by rw [← he,q.middle]

theorem VectorSection.match_values [T2Space E'] (e : E →L[ℂ] E')
    (he : ∀ g x, e (π g x) = π' g (e x)) :
    ∃ v : Y.X →L[ℂ] Y'.X, ∀ x t, T.ev t (v x) = e (S.ev t x) := by
  choose v hv using fun x ↦ T.full _ ((S.normalized x).map e he)
  let m : Y.X →ₗ[ℂ] Y'.X :=
    { toFun := v
      map_add' := fun x y ↦ T.separate _ _ fun t ↦ by rw [hv,map_add,map_add,map_add,hv,hv]
      map_smul' := fun c x ↦ T.separate _ _ fun t ↦ by rw [hv,map_smul,map_smul,map_smul,hv]; rfl }
  have : BaireSpace Y.X := frechet_baire _
  have hm : Continuous m := by
    apply continuous_of_graph m
    intro x y z hx hy
    apply T.separate
    intro t
    have h₁ := ((T.ev t).continuous.tendsto y).comp hy
    have h₂ := ((e.comp (S.ev t)).continuous.tendsto x).comp hx
    rw [show T.ev t (m x) = e (S.ev t x) from hv x t]
    exact tendsto_nhds_unique h₂ (h₁.congr' (Filter.Eventually.of_forall fun i ↦ hv (z i) t))
  exact ⟨⟨m,hm⟩,hv⟩

theorem VectorSection.identify [T2Space E] [T2Space E'] (e : E ≃L[ℂ] E')
    (he : ∀ g x, e (π g x) = π' g (e x)) :
    ∃ v : Y.X ≃L[ℂ] Y'.X, (∀ x t, T.ev t (v x) = e (S.ev t x)) ∧
      ∀ g x, v (Y.τ g x) = Y'.τ g (v x) := by
  obtain ⟨f,hf⟩ := S.match_values T e.toContinuousLinearMap he
  have he' (g) (x) : e.symm (π' g x) = π g (e.symm x) := by
    apply e.injective
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  obtain ⟨b,hb⟩ := T.match_values S e.symm.toContinuousLinearMap he'
  let v : Y.X ≃L[ℂ] Y'.X :=
    { f with
      invFun := b
      left_inv := fun x ↦ S.separate _ _ fun t ↦ by
        change S.ev t (b (f x)) = _
        rw [hb,hf]
        exact e.symm_apply_apply _
      right_inv := fun x ↦ T.separate _ _ fun t ↦ by
        change T.ev t (f (b x)) = _
        rw [hf,hb]
        exact e.apply_symm_apply _
      continuous_toFun := f.continuous
      continuous_invFun := b.continuous }
  refine ⟨v,hf,fun g x ↦ T.separate _ _ fun t ↦ ?_⟩
  change T.ev t (f _) = T.ev t (Y'.τ g (f x))
  rw [hf,S.right,T.right,hf]

end BMSZ.Theory.WavefrontRow
