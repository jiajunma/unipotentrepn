import CombUnipotent.Theory.WavefrontVectorTwist

/-! # One parabolic comparison for both determinant twists -/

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

open Orbit Orbit.MYD

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i k : Cases s xs} {Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i} {X : Smooth A}
  {u : Z.family.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}

variable {D : LocalData}

def RepresentativeSign (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
    (u : Z.family.Coordinates k) (D : LocalData) (X : Smooth A)
    (ψ : u.frame.native.large →* ℂ) : Prop :=
  ∃ (S : Sections A.toClassicalGroup) (T : Sections UG) (p : Pair Z u S.τ T.τ),
    Provenance D (model Z u p) ∧ Nonempty (VectorSection u ψ S.τ T) ∧
      ∃ (δ : Bool) (e : S.X ≃L[ℂ] X.E), ∀ g x,
        e (S.τ g x) = choice A.toClassicalGroup δ g • X.π g (e x)

theorem Representative.sign (a : Representative Z u D X ψ) : RepresentativeSign Z u D X ψ := by
  obtain ⟨S,T,p,h,v,e,he⟩ := a
  exact ⟨S,T,p,.registered h,v,false,e,fun g x ↦ (he g x).trans (one_smul ℂ _).symm⟩

theorem RepresentativeSign.represented (a : RepresentativeSign Z u D X ψ)
    (v : VectorSection u ψ X.π Y) : Represented Z u D X.π Y.τ := by
  obtain ⟨S,T,p,reg,⟨s⟩,δ,e,he⟩ := a
  obtain ⟨f,_,hf⟩ := s.identify_det v δ e he
  exact ⟨S,T,p,reg,.of_det δ e he,.of_det δ f hf⟩

end BMSZ.Theory.WavefrontRow
