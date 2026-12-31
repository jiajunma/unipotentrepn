import CombUnipotent.Theory.GoodIntegralOscillatorCWSimpleImage

/-! # Open quotient descent through a short exact sequence -/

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

variable {U V : Theory.Action R.G} (s : UnitaryLift.ShortExact U A V)
  (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)

theorem descends :
    let N := (f.comp s.i).range
    ∃ g : V.V →L[ℂ] (B.V ⧸ N), ∀ x, g (s.q x) = N.mkQ (f x) := by
  intro N
  obtain ⟨j,hj⟩ := s.q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr s.onto)
  let g := N.mkQ.comp (f.toLinearMap.comp j)
  have he (x) : g (s.q x) = N.mkQ (f x) := by
    have hz : j (s.q x) - x ∈ s.q.toLinearMap.ker :=
      LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr (LinearMap.congr_fun hj _))
    rw [s.exactness] at hz
    obtain ⟨u,hu⟩ := hz
    change N.mkQ (f (j (s.q x))) = _
    rw [← sub_eq_zero,← map_sub,← map_sub,← hu]
    exact (Submodule.Quotient.mk_eq_zero N).mpr ⟨u,rfl⟩
  have hc : Continuous g := by
    rw [(s.openMap.isQuotientMap s.q.continuous s.onto).continuous_iff]
    have hm : g ∘ s.q = N.mkQ ∘ f := funext he
    rw [hm]
    exact N.continuous_mkQ.comp f.continuous
  exact ⟨⟨g,hc⟩,he⟩

theorem image_preimage (g : V.V →L[ℂ] (B.V ⧸ (f.comp s.i).range))
    (h : ∀ x, g (s.q x) = (f.comp s.i).range.mkQ (f x)) :
    Set.range f = (f.comp s.i).range.mkQ ⁻¹' Set.range g := by
  let N := (f.comp s.i).range
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,h x⟩
  rintro ⟨v,hv⟩
  obtain ⟨x,rfl⟩ := s.onto v
  have hn : y - f x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp
    (show N.mkQ (y - f x) = 0 from by
      rw [map_sub]
      exact sub_eq_zero.mpr (hv.symm.trans (h x)))
  obtain ⟨u,hu⟩ := hn
  exact ⟨s.i u + x,(map_add f _ _).trans (eq_sub_iff_add_eq.mp hu)⟩

include m r e in
theorem step_closed (b : Object R B) (v : Object R V) (sv : V.Simple)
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
  have hc := simple_image m r v (b.quotient N c hs) sv g he
  rw [image_preimage s f g hg]
  exact hc.preimage N.continuous_mkQ

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
