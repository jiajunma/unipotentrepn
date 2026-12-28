import CombUnipotent.Theory.GoodIntegralOscillatorCWTopFactor

/-! # Closed composition series from a strict filtration bound -/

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

variable {l : ℕ}

theorem nonzero_width [Nontrivial A.V] (h : AtMost (operators A) l) : 0 < l :=
  h 1 ((Chain.start (bot_closed A)).step bot_lt_top (top_closed A))

include a m in
theorem decrease (h : AtMost (operators A) (l+1)) {M : Submodule ℂ A.V}
    (hm : Subrepresentation (operators A) M) (hp : M < ⊤) :
    AtMost (operators (cut A M hm.2)) l := by
  have e : (cut A M hm.2).Intertwines A M.subtypeL := fun _ _ ↦ rfl
  have hi : Function.Injective M.subtypeL := fun _ _ h ↦ Subtype.ext h
  have u : push (A := cut A M hm.2) (B := A) M.subtypeL ⊤ ≤ M := by
    apply Submodule.topologicalClosure_minimal _ _ hm.1
    rintro _ ⟨x,_,rfl⟩
    exact x.prop
  have ne := (lt_of_le_of_lt u hp).ne
  exact fun _ hn ↦ Nat.le_of_lt_succ
    (proper_bound (a.sub M hm.1 hm.2) a m M.subtypeL e hi h ne hn)

include a m in
theorem composition (h : AtMost (operators A) l) : GoodCoinvariant.Length (category R) A := by
  induction l generalizing A with
  | zero =>
    rcases subsingleton_or_nontrivial A.V with hs|hn
    · exact .zero hs
    exact ((Nat.lt_irrefl 0) (nonzero_width h)).elim
  | succ l ih =>
    rcases subsingleton_or_nontrivial A.V with hs|hn
    · exact .zero hs
    obtain ⟨M,hm,u⟩ := last_proper h
    have p := a.sub M hm.1 hm.2
    exact .step p a (a.quotient M hm.1 hm.2) (exact_cut hm.1 hm.2)
      (simple_quotient hm.1 hm.2 u) (ih p (decrease a m h hm u.1))

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
