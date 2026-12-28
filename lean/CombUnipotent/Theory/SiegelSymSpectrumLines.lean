import CombUnipotent.Theory.SiegelSymSpectrumEnter

/-! # Scalar rows are powers of the twisted compact determinant -/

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
variable {D : Picture B n} (T : Types D)

def scalar (n : ℕ) (t : ℤ) : Fin n → ℤ := fun _ ↦ t

def character (D : Picture B n) (t : ℤ) : R.native.K →* ℂ :=
  D.twist * SiegelFourier.power D.δ t

theorem acts (D : Picture B n) (t : ℤ) : ∀ y ∈ ℂ ∙ D.embed false (-t) 1,
    SiegelSteps.OnLine L (D.character t) y := by
  intro y hy a
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  let x := D.embed false (-t) 1
  have hd (b) : B.compact x b = D.character t b := by
    dsimp only [x]
    rw [D.evaluate,neg_neg,map_one,mul_one]
    rfl
  have he : L.τ (R.native.K.subtype a) x = (D.character t a) • x := by
    apply B.inj
    apply ContinuousMap.ext
    intro b
    rw [SiegelFourier.translate,map_smul,smul_apply,smul_eq_mul,hd,hd,map_mul,mul_comm]
  rw [map_smul,smul_comm]
  exact congrArg (c • ·) he

include T in
theorem line (t : ℤ) :
    T.label (scalar n t) = ℂ ∙ D.embed false (-t) 1 := by
  have ht : Antitone (scalar n t) := fun _ _ _ ↦ le_rfl
  have hp : Model 1 (liftWeight (scalar n t) (-t)) := by
    have h : liftWeight (scalar n t) (-t) = 0 := by
      funext i
      simp [liftWeight,scalar]
    rw [h]
    exact .unit
  have h := T.vector false _ ht _ 1 hp
  have he : ℂ ∙ D.embed false (-t) 1 ≤ T.label (scalar n t) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h.1)
  have hs : Stable L (ℂ ∙ D.embed false (-t) 1) := by
    intro a y hy
    rw [D.acts t _ hy a]
    exact Submodule.smul_mem _ _ hy
  exact le_antisymm ((T.simple _ ht).simple _ he hs
    ((ℂ ∙ D.embed false (-t) 1).ne_bot_iff.mpr
      ⟨_,Submodule.mem_span_singleton_self _,h.2⟩)) he

end Picture

end BMSZ.Theory.SiegelSymSpectrum
