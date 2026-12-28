import CombUnipotent.Theory.WavefrontVectorAnalytic

/-! # One normalized induction suffices for all analytic charts -/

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

def Representative (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
    (u : Z.family.Coordinates k) (D : LocalData) (X : Smooth A)
    (ψ : u.frame.native.large →* ℂ) : Prop :=
  ∃ (S : Sections A.toClassicalGroup) (T : Sections UG) (p : Pair Z u S.τ T.τ),
    model Z u p ∈ D.parabolics ∧ Nonempty (VectorSection u ψ S.τ T) ∧
      ∃ e : S.X ≃L[ℂ] X.E, ∀ g x, e (S.τ g x) = X.π g (e x)

theorem Representative.represented (a : Representative Z u D X ψ) (v : VectorSection u ψ X.π Y) :
    Represented Z u D X.π Y.τ := by
  obtain ⟨S,T,p,reg,⟨s⟩,e,he⟩ := a
  obtain ⟨f,_,hf⟩ := s.identify v e he
  exact ⟨S,T,p,.registered reg,.of_equiv e he,.of_equiv f hf⟩

theorem Representative.of_model (r : Result X) (p : Pair Z u X.π Y.τ)
    (h : model Z u p ∈ D.parabolics) (v : VectorSection u ψ X.π Y) :
    Representative Z u D X ψ := by
  have : CompleteSpace X.E := r.complete
  let S : Sections A.toClassicalGroup := ⟨X.E,X.π⟩
  exact ⟨S,Y,p,h,⟨v⟩,ContinuousLinearEquiv.refl ℂ X.E,fun _ _ ↦ rfl⟩

end BMSZ.Theory.WavefrontRow
