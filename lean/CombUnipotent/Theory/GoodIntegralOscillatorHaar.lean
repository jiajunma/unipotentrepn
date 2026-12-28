import CombUnipotent.Theory.GoodIntegralOscillatorAverage

/-! # The actual Hermitian form on the full Rallis quotient -/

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

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open RootDensity ActualMargins

variable {A U : ClassicalGroup} {l m k κ : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)
  (ph : d.Phases)

open Heisenberg.TensorIdentification
attribute [local instance] dk_inv inv

namespace Average

def haar : Positive.Form (Space d.ambient) :=
  (form d ha).liftQ₂ (relations (Symplectic.source d.ambient))
    (relations (Symplectic.source d.ambient)) (from_left d ha) (from_right d ha)

theorem haar_mk (x y : Model n) :
    haar d ha (proj (Symplectic.source d.ambient) x) (proj (Symplectic.source d.ambient) y) =
      form d ha x y := rfl

theorem hermitian : Comparison.Hermitian (residual d.ambient) (haar d ha) where
  cont := by
    have hp := (relations (Symplectic.source d.ambient)).isOpenQuotientMap_mkQ
    apply (hp.prodMap hp).continuous_comp_iff.mp
    exact cont d ha
  symm x y := by
    obtain ⟨a,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective y
    exact symm d ha a b
  invariant g x y := by
    obtain ⟨a,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective y
    exact invariant d ha g a b

def ground : Space d.ambient := proj (Symplectic.source d.ambient) (Vacuum.vector n)

include ph in
theorem ground_positive :
    ∃ a : ℝ, 0 < a ∧ haar d ha (ground d) (ground d) = a := by
  obtain ⟨a,h,e⟩ := SiegelVacuum.positive_average d ha ph
  refine ⟨a,h,?_⟩
  rw [ground,haar_mk,formula,bar_vector,← SiegelVacuum.vector_eq]
  exact e

end Average
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
