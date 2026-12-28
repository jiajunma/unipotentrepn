import CombUnipotent.Theory.GoodIntegralOscillatorCircleLadder

/-! # Closed invariant subspaces contain the two-term derivative -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)
  {N : Submodule ℂ L.X} (hN : IsClosed (N : Set L.X))
  (hA : ∀ g x, x ∈ N → L.τ g x ∈ N)

include hs hc hk hψ hN hA

theorem stable {n : ℤ} {x y w : L.X} (hx : mode B n x) (hx' : x ∈ N)
    (hy : mode B (n+1) y) (hw : mode B (n-1) w) :
    ((n:ℂ)+1) • y + (1-(n:ℂ)) • w ∈ N := by
  have := Moment.separating_quotient hN
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  let p := f.comp N.mkQL
  have h : (fun t ↦ p (L.τ (axis u hc t) x)) = fun _ ↦ 0 := by
    funext t
    change f (N.mkQL _) = 0
    rw [show N.mkQL _ = 0 from (Submodule.Quotient.mk_eq_zero N).mpr (hA _ x hx'),map_zero]
  have e := derivative B hs hc hk hψ hx hy hw p
  rw [h] at e
  rw [map_zero]
  exact e.unique (hasDerivAt_const _ _)

omit hs hc hk hψ hN hA in
theorem cancel {α : ℂ} (hα : α ≠ 0) {x : L.X} (hx : α • x ∈ N) : x ∈ N := by
  simpa only [inv_smul_smul₀ hα] using N.smul_mem α⁻¹ hx

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
