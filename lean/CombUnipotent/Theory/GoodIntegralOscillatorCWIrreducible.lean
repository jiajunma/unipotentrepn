import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmissible

/-! # A dense intertwiner from a simple object has simple target -/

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

variable (a : Object R A) (b : Object R B) (m : LiftMultiplicity R)
  (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hd : DenseRange f)

include a b m e hd

theorem finite_in_image (y : B.V)
    (hy : FiniteOrbit R.native.K.subtype (operators B) y) : y ∈ Set.range f := by
  obtain ⟨κ,hκ,hk,h⟩ := reproduced_inverse
    (finite_reproduced R.dk R.native.K.subtype (operators B) y (b.compact y) hy)
  obtain ⟨M,hM,hv⟩ := a.rank m κ hκ hk
  let T := M.map f.toLinearMap
  have hT : IsClosed (T : Set B.V) := T.isClosed_of_finiteDimensional
  have := b.frechet.poly
  have := separating_quotient hT
  suffices y ∈ T from by
    obtain ⟨x,_,hx⟩ := this
    exact ⟨x,hx⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let u := L.comp T.mkQL
  rw [map_zero]
  change u y = _
  rw [h u]
  apply closure_minimal _ (isClosed_eq (b.weak hκ u) continuous_const) (hd y)
  rintro _ ⟨x,rfl⟩
  obtain ⟨v,hv',hv''⟩ := hv x
  have hz : T.mkQL (f v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,hv',rfl⟩
  have hh := hv'' (u.comp f)
  change (∫ k, κ k * u (B.act (R.native.K.subtype k)⁻¹ (f x)) ∂R.dk) = 0
  change u (f v) = ∫ k, κ k * u (f (A.act (R.native.K.subtype k)⁻¹ x)) ∂R.dk at hh
  unfold Theory.Action.Intertwines at e
  simp only [e] at hh
  exact hh.symm.trans ((congrArg L hz).trans (map_zero _))

theorem dense_simple (sa : A.Simple) (nb : Nontrivial B.V) : B.Simple := by
  refine ⟨nb,?_⟩
  intro N c s
  have hs (g) (x) (hx : x ∈ N.comap f.toLinearMap) : A.act g x ∈ N.comap f.toLinearMap := by
    change f (A.act g x) ∈ N
    rw [e]
    exact s _ _ hx
  rcases sa.2 _ (c.preimage f.continuous) hs with h|h
  · left
    let U : Invariant (operators B) := ⟨N,c,s⟩
    let Z : Invariant (operators B) := ⟨⊥,isClosed_singleton,fun g x hx ↦ by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]⟩
    have := b.frechet.poly
    refine bot_unique (closed_span b.inverse R.native.separates b.accepts U Z ?_)
    intro y hy hf
    obtain ⟨x,rfl⟩ := finite_in_image a b m f e hd y hf
    have hx : x = 0 := (Submodule.eq_bot_iff _).mp h x hy
    exact (Submodule.mem_bot ℂ).mpr (by rw [hx,map_zero])
  right
  apply eq_top_iff.mpr
  intro y _
  refine closure_minimal ?_ c (hd y)
  rintro _ ⟨x,rfl⟩
  exact show x ∈ N.comap f.toLinearMap from h.symm ▸ Submodule.mem_top

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
