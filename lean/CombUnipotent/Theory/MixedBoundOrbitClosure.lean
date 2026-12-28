import CombUnipotent.Theory.MixedBoundOrbitNonempty

/-! # Transfer from a polynomially dense family of conjugates -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D) (I : TwoSidedIdeal R)


theorem top_projection (h : (1:R) ∉ I) :
    projects (variety v I) (projectionDimension (variety v I)) := by
  let n := projectionDimension (variety v I)
  change projects (variety v I) n
  by_contra he
  have h₀ : n ≠ 0 := fun h' ↦ he (h'.symm ▸ zero_projection (variety_nonempty v I h))
  have ht : n ≤ n - 1 := by
    apply csSup_le'
    intro k hk
    have h₁ : k ≤ n := projection_bound v I k hk
    have h₂ : k ≠ n := fun e ↦ he (e ▸ (show projects (variety v I) k from hk))
    omega
  omega

def inClosure {V : Type} [AddCommGroup V] [Module ℂ V]
    (U W : Set (End ℂ V)) : Prop :=
  ∀ p : Poly V, (∀ x ∈ W, Moment.ev x p = 0) → ∀ y ∈ U, Moment.ev y p = 0

theorem transfer_projection {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W : Set (End ℂ V)} (h : inClosure U W)
    {k : ℕ} {a : Fin k → Coordinate V} (h' : denseProjection U a) :
    denseProjection W a := by
  intro p hp
  apply h'
  intro x hx
  have he := h (rename a p) (by
    intro y hy
    unfold Moment.ev
    rw [eval_rename]
    exact hp y hy) x hx
  unfold Moment.ev at he
  rw [eval_rename] at he
  exact he

end BMSZ.Theory.MixedBound
