import CombUnipotent.Analysis.QuaternionPairFrames
import CombUnipotent.Analysis.HeisenbergCompact

/-! # The failure in §§6 and 7 on the actual two matrix groups

The coefficient, both Haar measures, both KAK decompositions and both
rank-one spherical estimates are fixed constructions.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

open MeasureTheory QuaternionicBoundary BMSZ.Analysis.Positive.Rallis
open BMSZ.Analysis.QuotientDual

theorem no_uniform (s : Form) :
    ¬ Oscillator.Uniform (fun g : Iso s ↦ fun _ : Fin 1 ↦ (matrices s).plane.radial g) := by
  rintro ⟨B,hB⟩
  have h := hB (a s (|B| + 1)) 0
  dsimp only at h
  rw [radial_abs,abs_abs,abs_of_pos (by positivity)] at h
  linarith [le_abs_self B]

/-- Lemma 6.8 as printed would force one of the two Cartan rays to be bounded. -/
theorem no_separated :
    ¬ ∃ p q : Seminorm ℂ (Model 8), Continuous p ∧ Continuous q ∧
      CoeffBound pairOsc.coeff p q (fun g ↦ Oscillator.separated 2 0 0
        (spCoord.coord g.1) (orthCoord.coord g.2)) := by
  intro h
  have he := (Oscillator.printed_iff pairFrames (by decide)).mp h
  exact (Oscillator.mixed_iff.mp he).elim (no_uniform .symplectic) (no_uniform .orthogonal)

def integrand (g : Sp) (h : Ostar) := pairOsc.vacuum (g,h) * pairOsc.vacuum (g,1)

theorem integrand_eq (g : Sp) (h : Ostar) :
    integrand g h = (oppositeTerm spCoord orthCoord (g,h) : ℂ) :=
  product_exact pairFrames pairSpherical g h

theorem no_fubini :
    ¬ Integrable (Function.uncurry integrand) (ds.prod dh) ∧
    (∀ g, Integrable (integrand g) dh) ∧ (∀ h, Integrable (fun g ↦ integrand g h) ds) ∧
    (¬ Integrable (fun g ↦ ∫ h, integrand g h ∂dh) ds) ∧
    (¬ Integrable (fun h ↦ ∫ g, integrand g h ∂ds) dh) :=
  ⟨absolute_failure pairFrames,fubini_failure pairFrames pairSpherical⟩

/-- A sharp exponent on the quotient, with the full polynomial control. -/
theorem first_sharp :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 8))) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ pairOsc.coeff (1,h)) p q c), 0 < c ∧
      Sharp (pairOsc.move.target pairOsc.move_laws) I (geometry .symplectic)
        2 (-1) (sp.xi (dk .symplectic)) :=
  direct_paper pairFrames pairSpherical

theorem opposite_sharp :
    ∃ (p q : Seminorm ℂ Tensor) (c : ℝ)
      (I : MatrixIntegral ds (source pairOsc) (source pairOsc) p q c),
      0 < c ∧ IsGreatest {η : ℝ | Nonempty (ReducedBound I.form (moveRight pairOsc)
        orthCoord.coord 2 η (orth.xi (dk .orthogonal)))} 1 :=
  reverse_native pairFrames pairSpherical

/-- Restricting to the embedded subgroup already contradicts the last
convergence test, for any ambient spherical function satisfying HC. -/
theorem opposite_failure {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 5 Ξ) :
    ∃ (p q : Seminorm ℂ Tensor) (c : ℝ)
      (I : MatrixIntegral ds (source pairOsc) (source pairOsc) p q c),
      0 < c ∧
      let X := {η : ℝ | Nonempty (ReducedBound I.form (moveRight pairOsc) embedded 2 η Ξ)}
      IsGreatest X (-3) ∧ ¬ ∃ (μ η a : ℝ) (L : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
        IsBounded 2 μ (orth.xi (dk .orthogonal)) L ∧ (∀ y, 1 ≤ a * L (orthCoord.coord y)) ∧
        η ∈ X :=
  reverse_ambient pairFrames pairSpherical hΞ

end BMSZ.Analysis.Principal.Model.QMat
