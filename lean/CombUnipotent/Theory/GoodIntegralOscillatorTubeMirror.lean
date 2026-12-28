import CombUnipotent.Theory.GoodIntegralOscillatorTubeIdentify

/-! # The mirror substitution in the compact type classification -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open MvPolynomial
open Pf
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

variable {x : Fin n → ℤ} {a : ℤ} {p : Polynomials n}

theorem opposite_member (hx : Antitone x) (hp : Model p (liftWeight x a)) :
    (e.picture B hc hψ).embed true a p ∈ e.label B hc hψ false (mirror x) := by
  obtain ⟨d,f,hf,he⟩ := e.denominator (B := B) hc hψ (p := p)
  have hw := e.reverse_highest (B := B) hc hψ hf hp he
  have hv := e.highest_member B hc hψ (Casimir.order hx) hw
  have hr := e.stable_reverse B hc hψ (e.label_simple B hc hψ false (Casimir.order hx)).stable hv
  rwa [unreversed,e.opposite_section B hc hψ he] at hr

theorem mirror_label (hx : Antitone x) :
    e.label B hc hψ true x = e.label B hc hψ false (mirror x) := by
  obtain ⟨a,p,hp⟩ := representative hx
  have ht := e.label_simple B hc hψ true hx
  have hs := e.label_simple B hc hψ false (Casimir.order hx)
  have hl : e.label B hc hψ true x ≤ e.label B hc hψ false (mirror x) := by
    rw [e.label_eq B hc hψ true hx hp]
    exact generated_le hs.stable (e.opposite_member B hc hψ hx hp)
  exact le_antisymm hl (hs.simple _ hl ht.stable ht.nonzero)

theorem vector (b : Bool) (hx : Antitone x) (hp : Model p (liftWeight x a)) :
    (e.picture B hc hψ).embed b a p ∈ e.label B hc hψ false (Tube.sign b x) ∧
      (e.picture B hc hψ).embed b a p ≠ 0 := by
  refine ⟨?_,e.nonzero B hc hψ b a hp⟩
  cases b
  · change _ ∈ e.label B hc hψ false x
    rw [e.label_eq B hc hψ false hx hp]
    exact contains _
  exact e.opposite_member B hc hψ hx hp

def Exhaustive : Prop :=
  ∀ V : Submodule ℂ L.X, Simple L V → ∃ x, Antitone x ∧ e.label B hc hψ false x = V

def types (h : e.Exhaustive B hc hψ) : (e.picture B hc hψ).Types where
  label := e.label B hc hψ false
  simple _ := e.label_simple B hc hψ false
  classify := h
  vector b _ hx _ _ := e.vector B hc hψ b hx

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
