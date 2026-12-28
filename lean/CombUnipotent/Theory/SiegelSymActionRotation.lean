import CombUnipotent.Theory.SiegelSymSpectrumAttach
import CombUnipotent.Theory.GoodIntegralOscillatorTubeSimple

/-! # Rotations in both symmetric polynomial charts -/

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
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

def Rotations (b : Bool) : Prop :=
  ∀ H : Fin n → Fin n → ℂ, opposite H = -H →
    ∃ A, start A ∧ tangent A H ∧ ∀ t, ∃ k : R.native.K, ∀ x j,
      star b (D.Z (x*k) j) = substitute (tensor (A t)) (fun i ↦ star b (D.Z x i)) j

theorem conjugate (h : D.Rotations false) : D.Rotations true := by
  intro H he
  obtain ⟨A,h₀,hd,hk⟩ := h _ (opposite_bar he)
  refine ⟨bar ∘ A,?_,?_,?_⟩
  · intro i j
    change conj (A 0 i j) = _
    rw [h₀]
    split <;> simp
  · intro i j
    have hu := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hd i j)
    change HasDerivAt _ (conj (bar H i j)) 0 at hu
    rw [Motion.bar,starRingEnd_self_apply] at hu
    exact hu
  intro t
  obtain ⟨k,hk⟩ := hk t
  refine ⟨k,fun x j ↦ ?_⟩
  exact (congrArg conj (hk x j)).trans (substitute_bar _ _ _)

theorem orient (h : D.Rotations false) (b : Bool) : D.Rotations b := by
  cases b
  · exact h
  exact D.conjugate h

end Picture

end BMSZ.Theory.SiegelSymSpectrum
