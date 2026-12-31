import CombUnipotent.Theory.GoodIntegralOscillatorCWCharacter

/-! # Closed range for a simple source from character independence -/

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

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  (m : LiftMultiplicity R) (r : characters R ∈ D.characters R.G)

include m r in
theorem dense_onto (a : Object R A) (b : Object R B) (sa : A.Simple)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hi : Function.Injective f)
    (hd : DenseRange f) : Function.Surjective f := by
  have := sa.1
  have sb := dense_simple a b m f e hd sa hi.nontrivial
  obtain ⟨u⟩ := CharacterSpace.simple_match r a b sa sb (trace_match a b f e hi hd)
  exact scalar_onto a m sa f e hi u

theorem injective_or_zero (sa : A.Simple) (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) :
    Function.Injective f ∨ f = 0 := by
  have hs : Stable A f.ker := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change f x = 0 at hx
    change f (A.act g x) = 0
    rw [e,hx,map_zero]
  rcases sa.2 _ f.isClosed_ker hs with h|h
  · exact .inl (LinearMap.ker_eq_bot.mp h)
  exact .inr (ContinuousLinearMap.ext fun x ↦
    (LinearMap.mem_ker.mp (show x ∈ f.ker from h.symm ▸ Submodule.mem_top)))

include m r in
theorem simple_image (a : Object R A) (b : Object R B) (sa : A.Simple)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) : IsClosed (Set.range f) := by
  rcases injective_or_zero sa f e with hi|rfl
  · let M := f.range.topologicalClosure
    have hc : IsClosed (M : Set B.V) := f.range.isClosed_topologicalClosure
    have hs : Stable B M := Globalization.stable (t := operators A) (r := operators B) e
    let u : A.V →L[ℂ] M := f.codRestrict M fun x ↦ f.range.le_topologicalClosure ⟨x,rfl⟩
    have hu : A.Intertwines (cut B M hs) u := fun g x ↦ Subtype.ext (e g x)
    have hj : Function.Injective u :=
      fun _ _ h ↦ hi (congrArg Subtype.val h)
    have hd : DenseRange u := by
      intro y
      apply closure_subtype.mpr
      refine closure_mono (s := Set.range f) ?_ y.prop
      rintro _ ⟨x,rfl⟩
      exact ⟨u x,⟨x,rfl⟩,rfl⟩
    have ht := dense_onto m r a (b.sub M hc hs) sa u hu hj hd
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨v,hv⟩ := ht ⟨y,hy⟩
    exact ⟨v,congrArg Subtype.val hv⟩
  · change IsClosed (Set.range (fun _ : A.V ↦ (0 : B.V)))
    rw [Set.range_const]
    exact isClosed_singleton

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
