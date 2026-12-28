import CombUnipotent.Theory.SiegelSymLabelsCompare

/-! # Choice-independent compact labels -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data)
include H

variable (b : Bool) {x : Fin n → ℤ} {p q : Polynomials n} {a d : ℤ}

theorem increase (hp : Model p (liftWeight x a)) (h : a ≤ d) :
    ∃ r, Model r (liftWeight x d) ∧
      generated L (D.embed b d r) =
        generated L (D.embed b a p) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = a + m := ⟨(d-a).toNat,by omega⟩
  clear h
  induction m with
  | zero => rw [Nat.cast_zero,add_zero]; exact ⟨p,hp,rfl⟩
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc]
    obtain ⟨r,hr,he⟩ := ih
    exact ⟨_,shifted hr,(D.shift_space H b _ hr).trans he⟩

theorem compare_ordered (hp : Model p (liftWeight x a)) (hq : Model q (liftWeight x d))
    (h : a ≤ d) :
    generated L (D.embed b d q) =
      generated L (D.embed b a p) := by
  obtain ⟨r,hr,he⟩ := D.increase H b hp h
  obtain ⟨c,rfl⟩ := proportional hr hq
  rw [← he]
  have hl : generated L (D.embed b d (c • r)) ≤
      generated L (D.embed b d r) := by
    apply generated_le (stable_generated _)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (contains _)
  exact le_antisymm hl ((D.simple H b d hr).simple _ hl (stable_generated _)
    (D.simple H b d hq).nonzero)

theorem compare (hp : Model p (liftWeight x a)) (hq : Model q (liftWeight x d)) :
    generated L (D.embed b d q) =
      generated L (D.embed b a p) := by
  rcases le_total a d with h|h
  · exact D.compare_ordered H b hp hq h
  exact (D.compare_ordered H b hq hp h).symm

def label (x : Fin n → ℤ) : Submodule ℂ L.X :=
  if h : Antitone x then
    generated L (D.embed b (representative h).choose
      (representative h).choose_spec.choose)
  else ⊥

theorem label_eq (h : Antitone x) (hp : Model p (liftWeight x a)) :
    D.label b x = generated L (D.embed b a p) := by
  rw [label,dite_eq_left h]
  exact D.compare H b hp (representative h).choose_spec.choose_spec

theorem label_simple (h : Antitone x) : Simple L (D.label b x) := by
  obtain ⟨a,p,hp⟩ := representative h
  rw [D.label_eq H b h hp]
  exact D.simple H b a hp

end Picture

end BMSZ.Theory.SiegelSymSpectrum
