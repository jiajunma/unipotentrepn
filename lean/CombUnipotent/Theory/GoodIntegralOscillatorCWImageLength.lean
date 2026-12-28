import CombUnipotent.Theory.GoodIntegralOscillatorCWImageStep

/-! # Closed images on the actual generated family from finite length and characters -/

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
variable {D : LocalData} [LocalAssumptions D]
  (m : LiftMultiplicity R) (r : characters R ∈ D.characters R.G)

include m r in
theorem length_closed (h : GoodCoinvariant.Length (category R) A)
    (b : Object R B) (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) :
    IsClosed (Set.range f) := by
  refine GoodCoinvariant.Length.rec (C := category R)
    (motive := fun Y _ ↦ ∀ u : Y.V →L[ℂ] B.V, Y.Intertwines B u → IsClosed (Set.range u))
    ?_ ?_ h f e
  · intro Y hs g _
    exact (Set.finite_range g).isClosed
  · intro U X V _ _ hv s sv _ ih f e
    exact step_closed m r s f e b hv sv <| ih (f.comp s.i)
      fun g x ↦ (congrArg f (s.inc g x)).trans (e g (s.i x))

include m r in
theorem derived (l : (category R).FiniteLength) : ClosedAt R := by
  intro E F _ _ _ _ _ _ _ _ t u ht hu p he
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  have a : Object R A := .base A ht
  have b : Object R B := .base B hu
  exact length_closed m r (l A a) b p he

theorem registered (p : pairs R ⊆ D.howePairs) (c : category R ∈ D.smoothCategories)
    (d : characters R ∈ D.characters R.G) : ClosedAt R :=
  derived (rank_of_closure fun Q h ↦ LocalAssumptions.howeClosure Q (p h)) d
    (LocalAssumptions.smoothFinite _ c)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
