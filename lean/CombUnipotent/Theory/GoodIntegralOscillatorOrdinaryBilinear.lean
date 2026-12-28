import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryFiltered

/-! # A single bilinear Howe problem on the genuine full quotient -/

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


namespace OrdinaryPair
open GoodCoinvariant
open InducedUnitary (operators)
open Analysis.SectionTen.Moment
variable {S R : ClassicalGroup} (W : OscillatorChoice.Standard R S)

/-- We retain only actual open quotients of the full lift, with good
filtrations on their compact finite vectors. -/
def target : Set (Theory.Action R.G) :=
  {Y | (full W).Quotient Y ∧ Filtered W.cover Y}

def restricted : GoodCoinvariant.Pair :=
  pair W {scalar S} (target W)

theorem filtered (hc : (restricted W).Closed) : Filtered W.cover (full W) :=
  (member W {scalar S} (target W) rfl hc).2

theorem target_closed (hc : (restricted W).Closed) : SimpleQuotients (target W) := by
  rintro A ⟨⟨f,hf,sf,of'⟩,_⟩ B ⟨g,hg,sg,og⟩ _
  have q : (full W).Quotient B := by
    refine ⟨g.comp f,?_,sg.comp sf,og.comp of'⟩
    intro a v
    rw [ContinuousLinearMap.comp_apply,hf,hg]
    rfl
  exact ⟨q,quotient_filtered W (filtered W hc) B q⟩

theorem sufficient (hc : (restricted W).Closed) (hh : (restricted W).Howe) : FiniteHowe W.Ω :=
  ⟨length W (filtered W hc),finite W (filtered W hc),
    howe W {scalar S} (target W) rfl (target_closed W hc) hc hh⟩

end OrdinaryPair
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
