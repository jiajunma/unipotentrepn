import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedScalar

/-! # Splitting a dense injection into an admissible target -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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
namespace Ordinary

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters R ∈ D.characters R.G)

variable (a : Object R A) (b : Admitted R B) (sa : A.Simple)
  (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)

include r a b sa e

theorem simple_inverse (sb : B.Simple) (hi : Function.Injective f) (hd : DenseRange f) :
    ∃ p : B.V →L[ℂ] A.V, Function.LeftInverse p f := by
  have a := admitted_of_injective a b f e hi
  obtain ⟨u⟩ := CharacterSpace.simple_match r a b sa sb (trace_match a b f e hi hd)
  let v := GoodTower.equivalence u
  let t := v.symm.toContinuousLinearMap.comp f
  have ht : A.Intertwines A t := by
    intro g x
    apply v.injective
    change v (v.symm (f (A.act g x))) = v (A.act g (v.symm (f x)))
    rw [v.apply_symm_apply,e]
    exact (GoodTower.intertwines u g _).trans
      (congrArg (B.act g) (v.apply_symm_apply (f x))) |>.symm
  obtain ⟨z,hz⟩ := scalar r a sa t ht
  have hn : z ≠ 0 := by
    have := sa.1
    obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
    intro he
    apply hx ((v.symm.injective.comp hi) ?_)
    exact (hz x).trans (by rw [he,zero_smul,Function.comp_apply,map_zero,map_zero])
  refine ⟨z⁻¹ • v.symm.toContinuousLinearMap,fun x ↦ ?_⟩
  change z⁻¹ • t x = x
  rw [hz x,inv_smul_smul₀ hn]

theorem dense_onto {l : ℕ} (h : AtMost (operators B) l)
    (hi : Function.Injective f) (hd : DenseRange f) : Function.Surjective f := by
  have := sa.1
  have : Nontrivial B.V := hi.nontrivial
  obtain ⟨M,hm,hM⟩ := last_proper h
  let g := M.mkQL.comp f
  have hg : A.Intertwines (out B M hm.1 hm.2) g :=
    fun a x ↦ congrArg M.mkQ (e a x)
  have hc := simple_quotient hm.1 hm.2 hM
  have hd' : DenseRange g :=
    M.mkQ_surjective.denseRange.comp hd M.continuous_mkQ
  have hj : Function.Injective g := by
    rcases injective_or_zero (B := out B M hm.1 hm.2) sa g hg with h'|h'
    · exact h'
    apply False.elim
    apply hM.1.not_ge
    intro y _
    refine closure_minimal ?_ hm.1 (hd y)
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (show g x = 0 from by rw [h']; rfl)
  obtain ⟨v,hv⟩ := simple_inverse r a (quotient b hm.1 hm.2) sa g hg hc hj hd'
  have hcl : IsClosed (Set.range f) := by
    have he : Set.range f = {y | f (v (M.mkQ y)) = y} := by
      ext y
      refine ⟨?_,fun e' ↦ ⟨_,e'⟩⟩
      rintro ⟨x,rfl⟩
      exact congrArg f (hv x)
    rw [he]
    exact isClosed_eq (f.continuous.comp (v.continuous.comp M.continuous_mkQ)) continuous_id
  exact fun y ↦ (closure_minimal (Set.Subset.refl _) hcl (hd y))

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
