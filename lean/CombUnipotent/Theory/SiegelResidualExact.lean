import CombUnipotent.Theory.SiegelResidualCount
import CombUnipotent.Theory.SiegelResidualPreimage

/-! # Exactness follows from the principal series length bound -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
variable {L : Sections R} (B : Dual P L) (r : Lower xs)
variable {T : Set (R.G → ℂ)}
  (c : ∀ j, SmoothDual Z j T)
  (e : ∀ j, Image P Z B j)
  (p : ∀ j, Projection P Z B j (c j) (e (reverse j)))

theorem exactness (hs : s = .Cstar) (hsetup : Setup s xs q)
    (u : ∀ i, Copy P i) (huc : ClosedSum P) (hua : Separate P)
    (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L)
    (hi : ClosedImages (factor P).τ Z.action) (hl : AtMost (factor P).τ (xs.sum + 1)) :
    (quotient P Z B c e p).ker = (upper P u).range := by
  have hu (i) : ∃ v : F.space i, v ≠ 0 := by
    refine ⟨SiegelRankOne.vector F i,fun hv ↦ (u i).nonzero ?_⟩
    rw [hv,map_zero]
  have hd (j) : ∃ v : Z.space j, v ≠ 0 := by
    obtain ⟨v,hv,_⟩ := single_test P Z B j c e p h hc ha
    exact ⟨v,hv⟩
  have h₁ := stage_chain (upper P u) hu (upper_injective P u hs huc hua)
    (upper_equivariant P u) (closed_upper P huc)
  have h₂ := layer_chain (σ := row Z) (quotient P Z B c e p) hd
    (surjective P Z B c e p h hc ha hi) (equivariant P Z B c e p)
  apply saturated h₁ h₂ (inclusion P Z B c e p u h hc ha)
  have he : xs.sum % 2 = 0 := by simpa [hs] using hsetup.parity
  rwa [both_counts hs hsetup.size he]

include p in
theorem sequence (hs : s = .Cstar) (hsetup : Setup s xs q)
    (u : ∀ i, Copy P i) (huc : ClosedSum P) (hua : Separate P)
    (hz : SignsMatch Z) (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L)
    (hi : ClosedImages (factor P).τ Z.action) (hl : AtMost (factor P).τ (xs.sum + 1)) :
    P.Decomposition :=
  .residual hs Z hz (upper P u) (quotient P Z B c e p) (upper_injective P u hs huc hua)
    (upper_equivariant P u) (surjective P Z B c e p h hc ha hi)
    (exactness P Z B c e p hs hsetup u huc hua h hc ha hi hl) (equivariant P Z B c e p)

end BMSZ.Theory.SiegelResidual
