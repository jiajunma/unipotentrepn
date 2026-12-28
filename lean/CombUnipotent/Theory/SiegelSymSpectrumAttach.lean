import CombUnipotent.Theory.SiegelSymSpectrumTransition

/-! # Spectrum and length from a realized twisted picture -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable {D : Picture B n} (T : Types D) {d : ℕ}

def spectrum (rows : D.Rows) (boosts : D.Boosts d) : SiegelBarrier.Spectrum L n d where
  label x V := T.label (half d x) = V
  classify := by
    intro V hv
    obtain ⟨x,hx,rfl⟩ := T.classify V hv
    exact ⟨full d x,full_weight hx d,by rw [half_full]⟩
  character := by
    intro r
    let t : ℤ := ((SiegelBarrier.value d r.val : ℤ)-d)/2
    refine ⟨D.character t,?_⟩
    rintro V rfl
    change ∀ v ∈ T.label (scalar n t), _
    rw [line T]
    exact D.acts t
  transition := by
    rintro x y hx hy i h hs V _ rfl
    exact ⟨T.label (half d y),T.simple _ (SiegelSymSpectrum.ordered hy),rfl,
      transition T rows boosts hx hy h hs⟩

end Picture

structure CompactModel (B : ScalarSection u ψ L) (n d : ℕ) extends Picture B n where
  types : toPicture.Types
  rows : toPicture.Rows
  boosts : toPicture.Boosts d

def CompactModel.spectrum {d : ℕ} (D : CompactModel B n d) : SiegelBarrier.Spectrum L n d :=
  Picture.spectrum D.types D.rows D.boosts

variable (P : SiegelProblem)

def Charts : Prop := ∀ i, ∃ α, SiegelBarrier.Parameter P i α ∧
  Nonempty (CompactModel (P.factors.normalized i) (P.xs.sum-1)
    ((P.xs.sum-1+α+1)/2))

theorem transitions (h : Charts P) : SiegelBarrier.Transitions P := by
  intro i
  obtain ⟨α,ha,⟨D⟩⟩ := h i
  exact ⟨α,ha,⟨D.spectrum⟩⟩

theorem bounds (h : Charts P) : SiegelLength.Bounds P :=
  SiegelBarrier.bounds P (transitions P h)

end BMSZ.Theory.SiegelSymSpectrum
