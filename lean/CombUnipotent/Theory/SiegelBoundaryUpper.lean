import CombUnipotent.Theory.SiegelBoundaryNormalized

/-! # The upper distribution for every signature and every twist in (7.21) -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

abbrev plane := P.factors.chart.frame.native

theorem signatures :
    P.s = .B ∨ P.s = .D ∨ P.s = .C ∨ P.s = .M ∨ P.s = .Cstar ∨ P.s = .Dstar := by
  cases P.s <;> simp

theorem natural (j : Cases P.s P.xs) :
    ∃ ψ, (plane P).Natural ψ ∧ ∀ t : (plane P).large,
      (plane P).char ψ t = row (plane P) j t * ‖(plane P).char ψ t‖ := by
  by_cases hs : P.s = .B ∨ P.s = .D
  · exact ⟨_,ordinary (plane P) j hs,normalized (plane P) j⟩
  have he : P.s = .C ∨ P.s = .M ∨ P.s = .Cstar ∨ P.s = .Dstar := by
    have := signatures P
    tauto
  let ψ := P.factors.ψ (first P.s)
  have hψ : (plane P).Natural ψ := P.factors.natural _
  refine ⟨ψ,hψ,fun t ↦ ?_⟩
  have hr : ψ t = (‖ψ t‖ : ℂ) := by
    rcases he with h|h|h
    · exact unit_weights _ (.inl h) hψ t
    · exact unit_weights _ (.inr h) hψ t
    exact SiegelCharacter.quaternion_real _ h hψ t
  have hu : row (plane P) j t = 1 := by
    by_cases hs' : P.s = .Cstar
    · exact star_phase (plane P) _ (P.family.phase j) hs' t
    exact balanced P j (nativeFrame (plane P)) (by tauto) (keeps (plane P) t)
  rw [hu,one_mul]
  exact SiegelCharacter.scalar_is_real _ hr

theorem upper : SiegelFrobenius.Boundary P.factors := by
  intro j
  obtain ⟨ψ,hψ,he⟩ := natural P j
  refine ⟨ψ,hψ,?_⟩
  apply SiegelDistribution.distribution _ _ (SiegelVacuum.upper P.setup j P.family)
    (P.family.phase j)
  intro t
  rw [twist_one P j (nativeFrame (plane P)) (keeps (plane P) t),one_mul,
    SiegelVacuum.size P.setup j P.family]
  exact (he t |>.trans (congrArg (row (plane P) j t * ·)
    (congrArg Complex.ofReal (SiegelCharacter.weight _ P.setup (Submodule.zero_mem _) hψ t)))).symm

end BMSZ.Theory.SiegelBoundary
