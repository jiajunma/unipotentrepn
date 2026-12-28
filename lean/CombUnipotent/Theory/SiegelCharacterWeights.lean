import CombUnipotent.Theory.SiegelCharacterParameter

/-! # Exact characters of the normalized representation and its smooth dual -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open RootDensity Diagonal.Forms
variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

variable {ψ : p.large →* ℂ} (hψ : p.Natural ψ)

abbrev determinant : p.large →* ℂ := p.siegel.complexDet p.paper

include hs hv hψ in
theorem weight (t : p.large) : ‖p.char ψ t‖ = ‖determinant p t‖ ^ ((xs.sum : ℝ)/2) := by
  have h := hψ.power.exponent _ _ _ _ _ _
  have he := p.induced_power h (ambient_positive hs hv F k) t
  rw [normalized hs hv F k,← p.siegel_block] at he
  exact he

include hs hv hψ in
theorem dual_weight (t : p.large) :
    ‖p.char (reciprocal ψ) t‖ = ‖determinant p t‖ ^ (((xs.sum : ℝ) - 4*parameter s)/2) := by
  have h := hψ.power.exponent _ _ _ _ _ _
  have he := p.induced_power (h.reciprocal _ _ _ _) (ambient_positive hs hv F k) t
  rw [reciprocal_power hs hv F k,← p.siegel_block] at he
  exact he

theorem twist (ψ χ : p.large →* ℂ) : p.char (ψ * χ) = p.char ψ * χ :=
  (mul_assoc _ _ _).symm

/-- The modular square root is real and positive. -/
theorem scalar_is_real {t : p.large} (h : ψ t = (‖ψ t‖ : ℂ)) :
    p.char ψ t = (‖p.char ψ t‖ : ℂ) := by
  rw [NativePlane.char,p.forms.induce_apply _ _ _ p.paper]
  rw [norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),Complex.ofReal_mul,← h]

theorem scalar_inverse_is_real {t : p.large} (h : ψ t = (‖ψ t‖ : ℂ)) :
    p.char (reciprocal ψ) t = (‖p.char (reciprocal ψ) t‖ : ℂ) := by
  apply scalar_is_real
  rw [reciprocal_apply,norm_inv,Complex.ofReal_inv,← h]

end BMSZ.Theory.SiegelCharacter
