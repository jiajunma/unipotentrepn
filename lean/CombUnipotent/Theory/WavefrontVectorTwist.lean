import CombUnipotent.Theory.WavefrontVectorChoice

/-! # Compatibility of normalized induction with the determinant on both groups -/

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

def twisted (Y : Sections U) (δ : Bool) : Sections U :=
  ⟨Y.X,(Weak.unit U δ).twist Y.τ⟩

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {Y : Sections U}

def VectorSection.det (S : VectorSection u ψ π Y) (δ : Bool) :
    VectorSection u ψ ((Weak.unit A δ).twist π) (twisted Y δ) where
  ev t := choice U δ t • S.ev t
  separate := by
    change ∀ x y : Y.X, (∀ t, choice U δ t • S.ev t x = choice U δ t • S.ev t y) → x = y
    intro x y h
    exact S.separate _ _ fun t ↦ by
      have he := congrArg (fun z ↦ choice U δ t • z) (h t)
      simpa only [smul_smul,choice_square,one_smul] using he
  right := by
    change ∀ g t (y : Y.X), choice U δ t • S.ev t (choice U δ g • Y.τ g y) =
      choice U δ (t*g) • S.ev (t*g) y
    intro g t y
    rw [map_mul,map_smul,smul_smul,S.right]
  normalized x := (S.normalized x).det δ (fun _ _ ↦ rfl)
  full := by
    intro f hf
    have h : Normalized u ψ π (fun y ↦ choice U δ y • f y) := by
      refine hf.det δ ?_
      intro g x
      change π g x = choice A δ g • choice A δ g • π g x
      rw [smul_smul,choice_square,one_smul]
    obtain ⟨x,hx⟩ := S.full _ h
    refine ⟨x,fun t ↦ ?_⟩
    change choice U δ t • S.ev t x = f t
    rw [hx,smul_smul,choice_square,one_smul]

omit [ContinuousSMul ℂ E] in
theorem VectorSection.identify_det [T2Space E]
    {E' : Type} [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E'] [T2Space E']
    [ContinuousSMul ℂ E'] {π' : A.G →* (E' →L[ℂ] E')} {Y' : Sections U}
    (S : VectorSection u ψ π Y) (T : VectorSection u ψ π' Y')
    (δ : Bool) (e : E ≃L[ℂ] E') (he : ∀ g x, e (π g x) = choice A δ g • π' g (e x)) :
    ∃ v : Y.X ≃L[ℂ] Y'.X,
      (∀ x t, T.ev t (v x) = choice U δ t • e (S.ev t x)) ∧
      ∀ g x, v (Y.τ g x) = choice U δ g • Y'.τ g (v x) := by
  obtain ⟨v,hv,h⟩ := S.identify (T.det δ) e he
  refine ⟨v,fun x t ↦ ?_,h⟩
  have ht : choice U δ t • T.ev t (v x) = e (S.ev t x) := hv x t
  rw [← ht,smul_smul,choice_square,one_smul]
  rfl

end BMSZ.Theory.WavefrontRow
