import CombUnipotent.Theory.GoodIntegralOscillatorCWComposition

/-! # Closed image from a length bound on the target alone -/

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
variable (a : Object R A) (b : Object R B) (m : LiftMultiplicity R)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hi : Function.Injective f)

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  (r : characters R ∈ D.characters R.G) {l : ℕ}

include a b m r e in
theorem closed_of_target (h : AtMost (operators B) l) : IsClosed (Set.range f) := by
  have hs : Stable A f.ker := by
    intro g x hx
    have h₀ : f x = 0 := hx
    change f (A.act g x) = 0
    rw [e,h₀,map_zero]
  let U := out A f.ker f.isClosed_ker hs
  have u : Object R U := a.quotient f.ker f.isClosed_ker hs
  let p := f.ker.liftQL f le_rfl
  have ep : U.Intertwines B p := by
    intro g y
    obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective y
    exact e g x
  have hp : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hy)
  have he : Set.range f = Set.range p := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨f.ker.mkQ x,rfl⟩
    rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective y
    exact ⟨x,rfl⟩
  rw [he]
  exact length_closed m r (composition u m (bounded u b m p ep hp h)) b p ep

include a b m r e in
theorem images_of_target (h : AtMost (operators B) l) : SiegelLength.Images (operators A) f := by
  intro M hm
  let p := f.comp M.subtypeL
  have ep : (cut A M hm.2).Intertwines B p := fun g z ↦ e g z.val
  have he : (M.map f.toLinearMap : Set B.V) = Set.range p := by
    ext y
    exact ⟨fun ⟨x,hx,e⟩ ↦ ⟨⟨x,hx⟩,e⟩,fun ⟨x,e⟩ ↦ ⟨x.val,x.prop,e⟩⟩
  rw [he]
  exact closed_of_target (a.sub M hm.1 hm.2) b m p ep r h

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
