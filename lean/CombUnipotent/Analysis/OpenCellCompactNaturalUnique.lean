import CombUnipotent.Analysis.OpenCellCompactNaturalNative

/-! # The four unique characters in Construction (7.21) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open BMSZ.Analysis.Polar.Lie
open OpenCell.Compact.Wallach

/-- The statement of (7.21) on the actual Siegel parabolic. -/
structure Natural (ψ : p.large →* ℂ) : Prop where
  continuous : Continuous ψ
  power : p.forms.CharacterPower p.space (p.splitCoordinates.middle p.space p.form)
    p.diagonal p.paper ψ s
  genuine : s = .B → ∀ t : p.large, R.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1

theorem natural_unique (h : s ≠ .B) (h' : s ≠ .D) :
    ∃! ψ, p.Natural ψ := by
  have he {φ ψ : p.large →* ℂ} (hJ : p.paper.s = -1)
      (hs : ∀ t, φ t ^ 2 = ψ t ^ 2) : φ = ψ := by
    apply p.siegel.equal_squares p.paper hJ _ hs
    intro x hx
    rw [p.siegel_faithful h x hx,map_one,map_one]
  cases s with
  | B => exact (h rfl).elim
  | D => exact (h' rfl).elim
  | C | M =>
    refine ⟨1,⟨continuous_const,fun _ ↦ rfl,fun e ↦ (h e).elim⟩,fun ψ hψ ↦ ?_⟩
    exact MonoidHom.ext (fun t ↦ hψ.power t)
  | Cstar =>
    have hj := p.quaternionic (.inl rfl)
    refine ⟨p.siegel.root p.paper,
      ⟨p.siegel.root_cont p.paper,?_,fun e ↦ (h e).elim⟩,fun ψ hψ ↦ he hj (fun t ↦ ?_)⟩
    · intro t
      rw [p.siegel.root_square p.paper hj,p.siegel_block]
    · rw [p.siegel.root_square p.paper hj,p.siegel_block]
      exact hψ.power t
  | Dstar =>
    have hj := p.quaternionic (.inr rfl)
    refine ⟨reciprocal (p.siegel.root p.paper),
      ⟨(p.siegel.root_cont p.paper).comp continuous_inv,p.opposite_square hj,
        fun e ↦ (h e).elim⟩,fun ψ hψ ↦ he hj (fun t ↦ ?_)⟩
    rw [p.opposite_square hj]
    exact hψ.power t

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
