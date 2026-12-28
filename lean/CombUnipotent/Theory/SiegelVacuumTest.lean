import CombUnipotent.Theory.SiegelVacuumAverage

/-! # A positive real Schwartz vector in the actual ambient model -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

open scoped SchwartzMap

def test (n : ℕ) : 𝓢(Analysis.Coord n, ℝ) := Vacuum.normal n • Vacuum.bell n

theorem test_positive {n : ℕ} (x : Analysis.Coord n) : 0 < test n x :=
  mul_pos (Heisenberg.normal_pos _) (exp_pos _)

def vector (n : ℕ) : Model n := (test n).postcompCLM Complex.ofRealCLM

theorem vector_eq (n : ℕ) : vector n = Vacuum.vector n := by
  ext1 x
  rw [Vacuum.vector_apply]
  rfl

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) {k κ : ℕ}
  (h : Appears S.sig A.sig U.sig k κ)

def overlap (g : S.G) :=
  ∫ x, ((d.ambient.atPoint (1,g)).op (vector n)) x * (test n x : ℂ)

theorem overlap_eq (g : S.G) : overlap d g = d.ambient.vacuum (1,g) := by
  rw [Oscillator.vacuum_eq,Heisenberg.pairing,← vector_eq,overlap]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ congrArg (_ * ·) (Complex.conj_ofReal _).symm

theorem integral (h : Appears S.sig A.sig U.sig k κ) :
    average d h (vector n) (vector n) = ∫ g, overlap d g ∂S.dg := by
  simp_rw [formula,overlap_eq,vector_eq]
  rfl

include h in
theorem overlap_integrable : Integrable (overlap d) S.dg := by
  have he : overlap d = fun g ↦ d.ambient.vacuum (1,g) := funext (overlap_eq d)
  rw [he]
  exact absolute d h _ _

variable (ph : d.Phases)
include ph h

theorem positive (g : S.G) : ∃ r : ℝ, 0 < r ∧ overlap d g = r := by
  rw [overlap_eq]
  exact (d.normalization ph).positive (h.ambient d.signature).2 g

theorem positive_average :
    ∃ r : ℝ, 0 < r ∧ average d h (vector n) (vector n) = r := by
  choose f hf he using positive d h ph
  have hi := overlap_integrable d h
  have hh : Integrable f S.dg := by
    rw [show overlap d = fun g ↦ (f g : ℂ) from funext he] at hi
    simpa using hi.re
  refine ⟨_,Positive.integral_positive S.nonzero hh hf,?_⟩
  simp_rw [integral,he,integral_complex_ofReal]

theorem detects : vector n ∉ (average d h).ker := by
  obtain ⟨r,hr,he⟩ := positive_average d h ph
  intro hx
  rw [LinearMap.mem_ker.mp hx,LinearMap.zero_apply] at he
  exact Complex.ofReal_ne_zero.mpr hr.ne' he.symm

end BMSZ.Theory.SiegelVacuum
