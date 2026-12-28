import CombUnipotent.Theory.SiegelLiftPair

/-! # Compact duality pairs the opposite factors only in the odd orthogonal row -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L) (B' : ScalarSection u (reciprocal ψ) L')

variable {η : u.frame.native.large →* ℂ} (D : ScalarSection u η L')

theorem across (hψ : Continuous ψ) (he : η = reciprocal ψ) (g : R.G) (x : L.X) (y : L'.X) :
    (∫ a, B.compact (L.τ g x) a * D.compact (L'.τ g y) a ∂R.dk) =
      ∫ a, B.compact x a * D.compact y a ∂R.dk := by
  subst η
  exact pairing_invariant B D hψ g x y

variable (P : F.SiegelFactors) {i j : Characters s}

theorem dual_pair (hs : (s = .B ∧ i ≠ j) ∨ (s = .D ∧ i = j)) (g : R.G)
    (x : (P.series i).X) (y : (P.series j).X) :
    (∫ a, (P.normalized i).compact ((P.series i).τ g x) a *
      (P.normalized j).compact ((P.series j).τ g y) a ∂R.dk) =
    ∫ a, (P.normalized i).compact x a * (P.normalized j).compact y a ∂R.dk := by
  have he : P.ψ j = reciprocal (P.ψ i) := by
    rcases hs with ⟨h,hij⟩|⟨h,rfl⟩
    · exact type_B P h hij
    exact self_dual P h i
  exact across (P.normalized i) (P.normalized j) (P.natural i).continuous he g x y

end BMSZ.Theory.SiegelLift
