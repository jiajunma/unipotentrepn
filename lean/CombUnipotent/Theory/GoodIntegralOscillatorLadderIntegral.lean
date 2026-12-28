import CombUnipotent.Theory.GoodIntegralOscillatorLadderProjection

/-! # Strict positivity of the actual Haar form on algebraic coinvariants -/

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


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

def diagonal (d : ClassicalGroup.Diagram S A U R l m n) (k : K n)
    (u : Model n) (g : S.G) := Heisenberg.pairing (rotated d k u g) u

theorem diagonal_cont (u : Model n) : Continuous (diagonal d k u) := by
  unfold diagonal
  simp only [pairing_wave]
  exact continuous_const.inner (wave_cont.comp (rotated_continuous u))

theorem diagonal_value (u : Model n) (g : S.G) : diagonal d k u g =
    d.ambient.coeff (1,g) ((turnModel k).op.symm u) (bar ((turnModel k).op.symm u)) := by
  rw [← coefficient]
  simp only [values,rotated_one]
  rfl

theorem diagonal_one {u : Model n} (h : u ≠ 0) : 0 < (diagonal d k u 1).re := by
  rw [diagonal,rotated_one,← wave_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ wave_injective).mpr h))

include h

theorem norm_integrable (u : Model n) : Integrable (diagonal d k u) S.dg := by
  exact (SiegelVacuum.absolute d h _ _).congr
    (Filter.Eventually.of_forall fun g ↦ (diagonal_value u g).symm)

theorem haar_formula (u : Model n) :
    Average.haar d h (quotient d k u) (quotient d k u) = ∫ g, diagonal d k u g ∂S.dg := by
  change Average.form d h ((turnModel k).op.symm u) ((turnModel k).op.symm u) = _
  rw [Average.formula,SiegelVacuum.formula]
  simp_rw [diagonal_value]

theorem strict_test {u : Model n} (hu : u ≠ 0)
    (ht : ∀ g : S.G, Positive.Nonnegative (diagonal d k u g)) :
    0 < (Average.haar d h (quotient d k u) (quotient d k u)).re := by
  have hi := norm_integrable (d := d) (k := k) h u
  have he : (∫ g, (diagonal d k u g).re ∂S.dg) = (∫ g, diagonal d k u g ∂S.dg).re :=
    integral_re hi
  rw [haar_formula,← he]
  exact integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp
    (diagonal_cont u)) hi.re (fun g ↦ (ht g).1) (diagonal_one hu).ne'

theorem strict_algebraic (hd : Decomposes d k) {u : Model n} (hu : u ∈ algebraic n)
    (hne : quotient d k u ≠ 0) :
    0 < (Average.haar d h (quotient d k u) (quotient d k u)).re := by
  obtain ⟨v,he,hv⟩ := test hd hu
  rw [← he] at hne ⊢
  exact strict_test h (fun hz ↦ hne (by rw [hz,map_zero])) hv

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
