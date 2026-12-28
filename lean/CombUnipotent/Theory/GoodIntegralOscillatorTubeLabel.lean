import CombUnipotent.Theory.GoodIntegralOscillatorTubeShift

/-! # A canonical compact space independent of the polynomial shift -/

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
open Analysis.OpenCell.Compact
open MvPolynomial
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

variable (b : Bool) {x : Fin n → ℤ} {p q : Polynomials n} {a d : ℤ}

theorem increase (hp : Model p (liftWeight x a)) (h : a ≤ d) :
    ∃ r, Model r (liftWeight x d) ∧
      generated L ((e.picture B hc hψ).embed b d r) =
        generated L ((e.picture B hc hψ).embed b a p) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = a + m := ⟨(d-a).toNat,by omega⟩
  clear h
  induction m with
  | zero => rw [Nat.cast_zero,add_zero]; exact ⟨p,hp,rfl⟩
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc]
    obtain ⟨r,hr,he⟩ := ih
    exact ⟨_,shifted hr,(e.shift_space B hc hψ b _ hr).trans he⟩

theorem compare_ordered (hp : Model p (liftWeight x a)) (hq : Model q (liftWeight x d))
    (h : a ≤ d) :
    generated L ((e.picture B hc hψ).embed b d q) =
      generated L ((e.picture B hc hψ).embed b a p) := by
  obtain ⟨r,hr,he⟩ := e.increase B hc hψ b hp h
  obtain ⟨c,rfl⟩ := Fischer.Skew.Compact.proportional hr hq
  rw [← he]
  have hl : generated L ((e.picture B hc hψ).embed b d (c • r)) ≤
      generated L ((e.picture B hc hψ).embed b d r) := by
    apply generated_le (stable_generated _)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (contains _)
  exact le_antisymm hl ((e.simple B hc hψ b d hr).simple _ hl (stable_generated _)
    (e.simple B hc hψ b d hq).nonzero)

theorem compare (hp : Model p (liftWeight x a)) (hq : Model q (liftWeight x d)) :
    generated L ((e.picture B hc hψ).embed b d q) =
      generated L ((e.picture B hc hψ).embed b a p) := by
  rcases le_total a d with h|h
  · exact e.compare_ordered B hc hψ b hp hq h
  exact (e.compare_ordered B hc hψ b hq hp h).symm

def label (x : Fin n → ℤ) : Submodule ℂ L.X :=
  if h : Antitone x then
    generated L ((e.picture B hc hψ).embed b (representative h).choose
      (representative h).choose_spec.choose)
  else ⊥

theorem label_eq (h : Antitone x) (hp : Model p (liftWeight x a)) :
    e.label B hc hψ b x = generated L ((e.picture B hc hψ).embed b a p) := by
  rw [label,dite_eq_left h]
  exact e.compare B hc hψ b hp (representative h).choose_spec.choose_spec

theorem label_simple (h : Antitone x) : Simple L (e.label B hc hψ b x) := by
  obtain ⟨a,p,hp⟩ := representative h
  rw [e.label_eq B hc hψ b h hp]
  exact e.simple B hc hψ b a hp

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
