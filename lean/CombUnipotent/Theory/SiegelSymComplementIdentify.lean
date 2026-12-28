import CombUnipotent.Theory.SiegelSymComplementScalar

/-! # Matching the conjugate chart with the reversed weight -/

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
open Skew.Compact (column)
open Matrix (fromBlocks)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data) {x : Fin n → ℤ} {a : ℤ} {p : Polynomials n}
include H

theorem opposite_member (hx : Antitone x) (hp : Model p (liftWeight x a)) :
    D.embed true a p ∈ D.label false (mirror x) := by
  obtain ⟨k,hk⟩ := D.reversal H
  obtain ⟨y,m,q,hy,hq,he⟩ := D.product H k hk hp.flag le_rfl
  have hu : liftWeight (mirror y) m = liftWeight (mirror x) (m-a) := by
    rw [weight_unique hy hp]
    funext i
    simp only [liftWeight,mirror]
    ring
  rw [hu] at hq
  have hq' : D.embed false (m-a) q ∈ D.label false (mirror x) := by
    rw [D.label_eq H false (order hx) hq]
    exact contains _
  have hr := (D.label_simple H false (order hx)).stable k _ hq'
  change L.τ (R.native.K.subtype k) (D.embed false (m-a) q) ∈ D.label false (mirror x) at hr
  rw [D.translate_reverse H k m a he] at hr
  exact ((D.label false (mirror x)).smul_mem_iff (mul_ne_zero (mul_ne_zero (monoid_ne D.twist k)
    (zpow_ne_zero (-(m-a)) (monoid_ne D.δ k))) (zpow_ne_zero m (D.det_ne H 1)))).mp hr

theorem mirror_label (hx : Antitone x) :
    D.label true x = D.label false (mirror x) := by
  obtain ⟨a,p,hp⟩ := representative hx
  have ht := D.label_simple H true hx
  have hs := D.label_simple H false (order hx)
  have hl : D.label true x ≤ D.label false (mirror x) := by
    rw [D.label_eq H true hx hp]
    exact generated_le hs.stable (D.opposite_member H hx hp)
  exact le_antisymm hl (hs.simple _ hl ht.stable ht.nonzero)

theorem vector (b : Bool) (hx : Antitone x) (hp : Model p (liftWeight x a)) :
    D.embed b a p ∈ D.label false (sign b x) ∧
      D.embed b a p ≠ 0 := by
  refine ⟨?_,D.nonzero H b a hp⟩
  cases b
  · change _ ∈ D.label false x
    rw [D.label_eq H false hx hp]
    exact contains _
  exact D.opposite_member H hx hp

def Exhaustive : Prop :=
  ∀ V : Submodule ℂ L.X, Simple L V → ∃ x, Antitone x ∧ D.label false x = V

def types (H : D.Data) (h : D.Exhaustive) : D.Types where
  label := D.label false
  simple _ := D.label_simple H false
  classify := h
  vector b _ hx _ _ := D.vector H b hx

end Picture

end BMSZ.Theory.SiegelSymSpectrum
