import CombUnipotent.Theory.SiegelCharacterWeights

/-! # Positive quaternionic characters and the constant dual weight at dimension two -/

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

theorem quaternion_root (hc : s = .Cstar) {ψ : p.large →* ℂ} (hψ : p.Natural ψ) :
    ψ = p.siegel.root p.paper := by
  subst s
  apply (p.natural_unique (by decide) (by decide)).unique hψ
  refine ⟨p.siegel.root_cont p.paper,?_,fun e ↦ nomatch e⟩
  intro t
  rw [p.siegel.root_square p.paper (p.quaternionic (.inl rfl)),p.siegel_block]

theorem quaternion_inverse (hd : s = .Dstar) {ψ : p.large →* ℂ} (hψ : p.Natural ψ) :
    ψ = reciprocal (p.siegel.root p.paper) := by
  subst s
  apply (p.natural_unique (by decide) (by decide)).unique hψ
  exact ⟨(p.siegel.root_cont p.paper).comp continuous_inv,
    p.opposite_square (p.quaternionic (.inr rfl)),fun e ↦ nomatch e⟩

theorem quaternion_real (hq : s = .Cstar ∨ s = .Dstar)
    {ψ : p.large →* ℂ} (hψ : p.Natural ψ) (t : p.large) : ψ t = (‖ψ t‖ : ℂ) := by
  have he : p.siegel.root p.paper t = (‖p.siegel.root p.paper t‖ : ℂ) := by
    change (Real.sqrt ‖determinant p t‖ : ℂ) = (‖(Real.sqrt ‖determinant p t‖ : ℂ)‖ : ℂ)
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases hq with h | h
  · rw [quaternion_root p h hψ]
    exact he
  · rw [quaternion_inverse p h hψ,reciprocal_apply,norm_inv,Complex.ofReal_inv,← he]

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open RootDensity Diagonal.Forms
variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
variable {ψ : p.large →* ℂ} (hψ : p.Natural ψ)

include hs hv hψ in
theorem quaternion_char (hq : s = .Cstar ∨ s = .Dstar) (t : p.large) :
    p.char ψ t = ((‖determinant p t‖ ^ ((xs.sum : ℝ)/2) : ℝ) : ℂ) := by
  rw [scalar_is_real p (quaternion_real p hq hψ t),weight p hs hv hψ]

include hs hv hψ in
theorem quaternion_dual (hq : s = .Cstar ∨ s = .Dstar) (t : p.large) :
    p.char (reciprocal ψ) t =
      ((‖determinant p t‖ ^ (((xs.sum : ℝ) - 4 * parameter s)/2) : ℝ) : ℂ) := by
  rw [scalar_inverse_is_real p (quaternion_real p hq hψ t),dual_weight p hs hv hψ]

include hs hv hψ in
theorem boundary (hc : s = .Cstar) (hk : xs.sum = 2) :
    p.char ψ = determinant p ∧ p.char (reciprocal ψ) = 1 := by
  constructor
  · apply MonoidHom.ext
    intro t
    rw [quaternion_char p hs hv hψ (.inl hc),hk]
    norm_num
    exact p.siegel.quaternionic_det p.paper (p.quaternionic (.inl hc)) _ (p.siegel.topUnit t).isUnit
  · apply MonoidHom.ext
    intro t
    rw [quaternion_dual p hs hv hψ (.inl hc),hk,congrArg parameter hc]
    norm_num [parameter]

end BMSZ.Theory.SiegelCharacter
