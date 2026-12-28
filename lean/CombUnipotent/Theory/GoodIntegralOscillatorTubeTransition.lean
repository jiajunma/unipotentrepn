import CombUnipotent.Theory.GoodIntegralOscillatorTubeEnter

/-! # Both orientations of the quaternionic compact transition -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable {D : Picture B n} (T : Types D) {x y : Fin n → ℤ} {i : Fin n}

variable (rows : D.Rows) (boosts : D.Boosts)
include T rows boosts

theorem both (h : Adjacent x y i) (he : SiegelTube.product i x ≠ 0) :
    Coefficient L (T.label x) (T.label y) (SiegelTube.product i x) ∧
      Coefficient L (T.label y) (T.label x) (SiegelTube.product i x) := by
  have ha := arrows h he
  refine ⟨enter T rows boosts false h.low h.high ha.1 _,?_⟩
  have hr := enter T rows boosts true (Casimir.order h.high) (Casimir.order h.low) ha.2
    (SiegelTube.product i x)
  simpa only [sign,ite_true,twice] using hr

theorem transition (hx : Antitone x) (hy : Antitone y) {c : ℤ} (h : SiegelTube.Edge i x y c) :
    Coefficient L (T.label x) (T.label y) c ∧ Coefficient L (T.label y) (T.label x) c := by
  rcases h.pair with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · exact both T rows boosts ⟨hx,hy,ha,h.same⟩ h.nonzero
  exact (both T rows boosts ⟨hy,hx,ha,fun j he ↦ (h.same _ he).symm⟩ h.nonzero).symm

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
