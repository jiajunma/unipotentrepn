import CombUnipotent.Theory.GoodIntegralOscillatorLowerData

/-! # Closed images of projections on invariant linear relations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Filter Topology

namespace Relation

variable {G X Y W : Type*} [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : G → X →L[ℂ] X} {σ : G → Y →L[ℂ] Y} {ρ : G → W →L[ℂ] W}

def Stable (π : G → X →L[ℂ] X) (σ : G → Y →L[ℂ] Y) (N : Submodule ℂ (X × Y)) :=
  ∀ g x y, (x,y) ∈ N → (π g x,σ g y) ∈ N

/-- The closed-image theorem on all closed invariant subspaces
of the product, for the two coordinate projections. -/
def ClosedProjections (π : G → X →L[ℂ] X) (σ : G → Y →L[ℂ] Y) :=
  ∀ N : Submodule ℂ (X × Y), IsClosed (N : Set (X × Y)) → Stable π σ N →
    IsClosed (Prod.fst '' (N : Set (X × Y))) ∧ IsClosed (Prod.snd '' (N : Set (X × Y)))

def LeftClosed (π : G → X →L[ℂ] X) (σ : G → Y →L[ℂ] Y) :=
  ∀ N : Submodule ℂ (X × Y), IsClosed (N : Set (X × Y)) → Stable π σ N →
    IsClosed (Prod.fst '' (N : Set (X × Y)))

variable (h : ClosedProjections π σ)
include h

omit [Group G] in
theorem images [T2Space Y] : ClosedImages π σ := by
  intro f he
  let N := f.toLinearMap.graph
  have hc : IsClosed (N : Set (X × Y)) :=
    isClosed_eq continuous_snd (f.continuous.comp continuous_fst)
  have hs : Stable π σ N := by
    intro g x y hy
    change y = f x at hy
    change σ g y = f (π g x)
    rw [he,hy]
  have e : Set.range f = Prod.snd '' (N : Set (X × Y)) :=
    Set.ext fun y ↦ ⟨fun ⟨x,hx⟩ ↦ ⟨(x,y),hx.symm,rfl⟩,
      fun ⟨z,hz,e⟩ ↦ ⟨z.1,Eq.trans (Eq.symm hz) e⟩⟩
  rw [e]
  exact (h N hc hs).2

omit [Group G] in
theorem factor (p : Y →L[ℂ] W) (hp : Function.Surjective p)
    (he : ∀ g y, p (σ g y) = ρ g (p y)) : LeftClosed π ρ := by
  intro N hn hs
  let q := (ContinuousLinearMap.id ℂ X).prodMap p
  let M := N.comap q.toLinearMap
  have hm : IsClosed (M : Set (X × Y)) := hn.preimage q.continuous
  have ht : Stable π σ M := by
    intro g x y hxy
    change (π g x,p (σ g y)) ∈ N
    rw [he]
    exact hs g x (p y) hxy
  have e : Prod.fst '' (N : Set (X × W)) = Prod.fst '' (M : Set (X × Y)) := by
    ext x
    constructor
    · rintro ⟨⟨x,w⟩,hx,rfl⟩
      obtain ⟨y,rfl⟩ := hp w
      exact ⟨(x,y),hx,rfl⟩
    rintro ⟨⟨x,y⟩,hx,rfl⟩
    exact ⟨(x,p y),hx,rfl⟩
  rw [e]
  exact (h M hm ht).1

end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
