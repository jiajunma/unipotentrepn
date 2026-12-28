import CombUnipotent.Theory.GoodIntegralOscillatorTubeTransition
import CombUnipotent.Theory.GoodIntegralOscillatorTubeLines

/-! # Deriving the tube spectrum from compact polynomial sections -/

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

def spectrum (rows : D.Rows) (boosts : D.Boosts) : SiegelTube.Spectrum L n where
  label x V := T.label x = V
  classify := T.classify
  lines t := SiegelFourier.power (Quat.det R) ((t.val:ℤ) - n)
  character := by
    rintro t V rfl
    exact character T t
  transition := by
    rintro x y hx hy i c h V _ rfl
    exact ⟨T.label y,T.simple y hy,rfl,transition T rows boosts hx hy h⟩

end Picture

structure CompactModel (B : ScalarSection u ψ L) (n : ℕ) extends Picture B n where
  types : toPicture.Types
  rows : toPicture.Rows
  boosts : toPicture.Boosts

def CompactModel.spectrum (D : CompactModel B n) : SiegelTube.Spectrum L n :=
  Picture.spectrum D.types D.rows D.boosts

theorem length (D : CompactModel B n) (h : u.frame.native.Natural ψ) :
    SiegelResidual.AtMost L.τ (2*n+1) := D.spectrum.length B h

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
