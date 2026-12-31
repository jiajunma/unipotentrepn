import CombUnipotent.Theory.GoodIntegralOscillatorCWBoundedImage

/-! # Bounding the height by a finite separating family of maps -/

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
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  (m : LiftMultiplicity R) (r : characters R ∈ D.characters R.G)

theorem at_zero [Subsingleton A.V] : AtMost (operators A) 0 := by
  intro n hn
  generalize (⊤ : Submodule ℂ A.V) = N at hn
  cases hn with
  | start _ => exact le_rfl
  | step _ h _ => exact (h.ne (Subsingleton.elim _ _)).elim

theorem one_step (ha : A.Simple) : AtMost (operators A) 1 := by
  intro n hn
  generalize (⊤ : Submodule ℂ A.V) = N at hn
  cases hn with
  | start => exact Nat.zero_le _
  | @step M _ n u h _ =>
    have he := (ha.2 _ (last_sub u).1 (last_sub u).2).resolve_right h.ne_top
    subst M
    cases u with
    | start => exact le_rfl
    | step _ ht _ => exact (not_lt_of_ge bot_le ht).elim

variable {I : Type} {Y : I → Theory.Action R.G}
    (a : Object R A) (b : ∀ i, Object R (Y i))
    (p : ∀ i, A.V →L[ℂ] (Y i).V) (e : ∀ i, A.Intertwines (Y i) (p i))

include a b m r e in
theorem eliminate (s : Finset I) (w : I → ℕ) (h : ∀ i, AtMost (operators (Y i)) (w i))
    (hs : ∀ x, (∀ i ∈ s, p i x = 0) → x = 0) : AtMost (operators A) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have : Subsingleton A.V := ⟨fun x y ↦ (hs x (by simp)).trans (hs y (by simp)).symm⟩
    rw [Finset.sum_empty]
    exact at_zero
  | @insert i s hi ih =>
    let M := (p i).ker
    have hm : Stable A M := by
      intro g x hx
      have he : p i x = 0 := hx
      change p i (A.act g x) = 0
      rw [e i,he,map_zero]
    let U := cut A M hm
    have u : Object R U := a.sub M (p i).isClosed_ker hm
    let q (j) := (p j).comp M.subtypeL
    have eq (j) : U.Intertwines (Y j) (q j) := fun g z ↦ e j g z.val
    have hq : ∀ x : M, (∀ j ∈ s, q j x = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext
      apply hs
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact x.prop
      exact hx j hj
    have hU := ih u q eq hq
    have hg : U.Intertwines A M.subtypeL := fun _ _ ↦ rfl
    have hk : ∀ x, p i x = 0 → ∃ z, M.subtypeL z = x := fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩
    rw [Finset.sum_insert hi]
    intro n hn
    obtain ⟨v,t,hv,ht,hle⟩ := SiegelLength.split (τ := operators (Y i))
      (ρ := operators U) (images_of_target a (b i) m (p i) (e i) r (h i))
      (e i) hg hk (fun _ _ he ↦ Subtype.ext he) hn
    rw [Submodule.comap_top] at ht
    obtain ⟨z,hz,he,_⟩ := SiegelLength.extend hv (top_closed (Y i)) le_top
    exact hle.trans (Nat.add_le_add (he.trans (h i z hz)) (hU _ ht))

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
