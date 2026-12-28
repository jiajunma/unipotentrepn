import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTensor
import CombUnipotent.Theory.GoodIntegralOscillatorAction
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTransfer
import CombUnipotent.Theory.GoodCoinvariantJoint

/-! # The scalar source and its actual oscillator coinvariants -/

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
variable {S R : ClassicalGroup} (W : OscillatorChoice.Standard R S)
  (C : Set (Theory.Action S.G)) (D : Set (Theory.Action R.G))

def scalar (S : ClassicalGroup) : Theory.Action S.G where
  V := ℂ
  act := 1
  cont _ := continuous_id

theorem scalar_simple (S : ClassicalGroup) : (scalar S).Simple :=
  ⟨inferInstanceAs (Nontrivial ℂ),fun U _ _ ↦
    IsSimpleOrder.eq_bot_or_eq_top (α := Submodule ℂ ℂ) U⟩

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

abbrev oscillator := OscillatorChoice.action (MulEquiv.refl _) (MulEquiv.refl _) W

def pair : GoodCoinvariant.Pair where
  source := ⟨S.G,C⟩
  target := ⟨R.G,D⟩
  W := oscillator W

abbrev full := GoodCoinvariant.quotient (oscillator W)

theorem tensor_equivariant (g : R.G) (h : S.G) (z : ℂ) (x : Model W.l) :
    unit (Model W.l) (pureTensor ((scalar S).act h z) ((oscillator W).act (g,h) x)) =
      (oscillator W).act (g,h) (unit (Model W.l) (pureTensor z x)) := by
  change unit (Model W.l) (pureTensor z ((W.Ω.atPoint (g,h)).op x)) =
    (W.Ω.atPoint (g,h)).op (unit (Model W.l) (pureTensor z x))
  rw [unit_pure,unit_pure,map_smul]

theorem member (hs : scalar S ∈ C) (h : (pair W C D).Closed) : full W ∈ D :=
  h _ hs (oscillator W) ⟨unit (Model W.l),tensor_equivariant W⟩ _
    (GoodCoinvariant.canonical (oscillator W))

/-- The same Hausdorff quotient is used in the orbital integral and
in the jointly equivariant pairing. -/
def projection : (pair W C D).Projection (scalar S) (full W) := by
  let t := GoodCoinvariant.product (GoodCoinvariant.canonical (oscillator W))
  let q := t.choose
  obtain ⟨hq,he⟩ := t.choose_spec
  exact ⟨q.comp (unit (Model W.l)).toContinuousLinearMap,
    hq.comp (unit (Model W.l)).surjective,
    fun g h z x ↦ (congrArg q (tensor_equivariant W g h z x)).trans (he _ _ _)⟩

end OrdinaryPair
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
