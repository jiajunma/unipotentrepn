import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalOnto
import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalQuotient

/-! # Closed images from character independence and bounds on the two modules -/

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
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace LocalImage

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters R ∈ D.characters R.G)

include r

theorem simple_closed (a : Object R A) (b : Object R B) (sa : A.Simple)
    {l : ℕ} (h : AtMost (operators B) l)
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
    have ht := dense_onto r a (b.sub M hc hs) sa u hu (cut_bound hc hs h) hj hd
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨v,hv⟩ := ht ⟨y,hy⟩
    exact ⟨v,congrArg Subtype.val hv⟩
  · change IsClosed (Set.range (fun _ : A.V ↦ (0 : B.V)))
    rw [Set.range_const]
    exact isClosed_singleton

section
variable {U V : Theory.Action R.G} (s : UnitaryLift.ShortExact U A V)
  (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)
include e

theorem step_closed (b : Object R B) {l : ℕ} (hb : AtMost (operators B) l)
    (v : Object R V) (sv : V.Simple)
    (c : IsClosed (Set.range (f.comp s.i))) : IsClosed (Set.range f) := by
  let N := (f.comp s.i).range
  have hs : Stable B N := by
    rintro a _ ⟨u,rfl⟩
    exact ⟨U.act a u,show f (s.i (U.act a u)) = B.act a (f (s.i u)) from by rw [s.inc,e]⟩
  obtain ⟨g,hg⟩ := descends s f
  have he : V.Intertwines (out B N c hs) g := by
    intro a y
    obtain ⟨x,rfl⟩ := s.onto y
    rw [← s.proj]
    exact (hg _).trans ((congrArg N.mkQ (e a x)).trans
      (congrArg ((out B N c hs).act a) (hg x).symm))
  have hc := simple_closed r v (b.quotient N c hs) sv
    (quotient_bound c hs hb) g he
  rw [image_preimage s f g hg]
  exact hc.preimage N.continuous_mkQ

end

theorem length_closed (h : GoodCoinvariant.Length (category R) A)
    (b : Object R B) {l : ℕ} (hb : AtMost (operators B) l)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) :
    IsClosed (Set.range f) := by
  refine GoodCoinvariant.Length.rec (C := category R)
    (motive := fun Y _ ↦ ∀ u : Y.V →L[ℂ] B.V, Y.Intertwines B u → IsClosed (Set.range u))
    ?_ ?_ h f e
  · intro Y hs g _
    exact (Set.finite_range g).isClosed
  · intro U X V _ _ hv s sv _ ih f e
    exact step_closed r s f e b hb hv sv <| ih (f.comp s.i)
      fun g x ↦ (congrArg f (s.inc g x)).trans (e g (s.i x))

end LocalImage
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
