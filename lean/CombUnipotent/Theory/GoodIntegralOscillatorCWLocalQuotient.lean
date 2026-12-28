import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalLength

/-! # A surjection pulls a strict invariant filtration back -/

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

variable {D : LocalData} [LocalAssumptions D] (r : characters R ∈ D.characters R.G)
  (a : Object R A) (b : Object R B) (sa : A.Simple)
  (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)

variable {n l : ℕ}

include e in
theorem lift_chain (hs : Function.Surjective f) {N : Submodule ℂ B.V}
    (h : Chain (operators B) ⊥ N n) :
    ∃ m, Chain (operators A) ⊥ (N.comap f.toLinearMap) m ∧ n ≤ m := by
  induction h with
  | start h =>
    obtain ⟨m,hm,he,_⟩ := SiegelLength.extend (Chain.start (bot_closed A))
      (SiegelLength.preimage (π := operators B) (ρ := operators A) (i := f) e h) bot_le
    exact ⟨m,hm,he⟩
  | @step M N n h hlt hN ih =>
    obtain ⟨m,hm,he⟩ := ih
    have hlt' : M.comap f.toLinearMap < N.comap f.toLinearMap := by
      refine ⟨Submodule.comap_mono hlt.le,fun hh ↦ hlt.not_ge ?_⟩
      intro y hy
      obtain ⟨x,rfl⟩ := hs y
      exact hh (show x ∈ N.comap f.toLinearMap from hy)
    have h' := SiegelLength.preimage (π := operators B) (ρ := operators A) (i := f) e hN
    exact ⟨m+1,hm.step hlt' h',Nat.succ_le_succ he⟩

theorem quotient_bound {M : Submodule ℂ B.V} (c : IsClosed (M : Set B.V))
    (s : Stable B M) (h : AtMost (operators B) l) : AtMost (operators (out B M c s)) l := by
  intro n hn
  have he : B.Intertwines (out B M c s) M.mkQL := fun _ _ ↦ rfl
  obtain ⟨m,hm,h'⟩ := lift_chain (B := out B M c s) M.mkQL he M.mkQ_surjective hn
  rw [Submodule.comap_top] at hm
  exact h'.trans (h m hm)

end LocalImage
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
