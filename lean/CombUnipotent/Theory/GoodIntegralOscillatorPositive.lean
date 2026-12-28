import CombUnipotent.Theory.GoodIntegralOscillatorHaar
import CombUnipotent.Theory.GoodIntegralOscillatorAdmissible

/-! # Fixing the invariant inner product by the vacuum value of (7.8) -/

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

variable (h : ClassicalInput) (hs : 2 ≤ S.sig.dim)

/-- The scalar is the ratio of vacuum norms, with no choice of phase. -/
def ratio (B : Positive.Form (Space d.ambient)) : ℝ :=
  (haar d ha (ground d) (ground d)).re / (B (ground d) (ground d)).re

section Single

variable (hc : Conclusion d.ambient)
  (hm : Admissible R.dk R.native.K.subtype (residual d.ambient))

include ph hc hm

theorem scale {B : Positive.Form (Space d.ambient)}
    (b : UnitaryForm (fun g ↦ residual d.ambient g) B) :
    0 < ratio d ha B ∧ ∀ x y, haar d ha x y = (ratio d ha B : ℂ) * B x y := by
  obtain ⟨a,hp,he⟩ := ground_positive d ha ph
  obtain ⟨z,hz⟩ := Comparison.proportional (t := residual d.ambient)
    b (hermitian d ha) hc.nonzero hm
    (inverse_compact _) R.native.separates hc.simple
  simp only [ratio,he,Complex.ofReal_re]
  exact Comparison.scale (t := residual d.ambient) b (vacuum d ha ph) hp he hz

theorem unitary_of_admissible : UnitaryForm (fun g ↦ residual d.ambient g) (haar d ha) where
  continuous := (hermitian d ha).cont
  hermitian := (hermitian d ha).symm
  invariant := (hermitian d ha).invariant
  positive x hx := by
    obtain ⟨B,hb⟩ := hc.unitary
    obtain ⟨hr,e⟩ := scale d ha ph hc hm hb
    rw [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos hr (hb.positive x hx)

end Single

include ph h hs in
theorem unitary : UnitaryForm (fun g ↦ residual d.ambient g) (haar d ha) :=
  unitary_of_admissible d ha ph (actual d ha ph h hs) (actual_admissible d ha ph h hs)

theorem strict_of_unitary
    (hb : UnitaryForm (fun g ↦ residual d.ambient g) (haar d ha)) (x : Model n) :
    0 < (SiegelVacuum.average d ha x (bar x)).re ↔
      x ∉ relations (Symplectic.source d.ambient) := by
  let p := proj (Symplectic.source d.ambient)
  change 0 < (haar d ha (p x) (p x)).re ↔ _
  rw [← Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hp h ↦ by
    change p x = 0 at h
    simp [h] at hp, hb.positive _⟩

include ph h hs in
theorem strict (x : Model n) :
    0 < (SiegelVacuum.average d ha x (bar x)).re ↔
      x ∉ relations (Symplectic.source d.ambient) :=
  strict_of_unitary d ha (unitary d ha ph h hs) x

end Average
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
