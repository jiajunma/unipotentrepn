import CombUnipotent.Theory.SiegelGraphModel

/-! # The actual compact-picture action in graph coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

open SiegelLength

namespace Model
variable {G : Chart S Q n} (B : Model G)

def Normalized (_S : ScalarSection u ψ L) (n : ℕ) : Prop :=
  ∀ p, u.frame.native.char ψ p = ((‖(plane u.frame.native).det p‖ ^ n : ℝ) : ℂ)

theorem evaluate (hn : Normalized S n) (a : R.native.K) (g : R.G) :
    ∃ c : R.native.K,
      B.move B.top a g * (B.move B.bottom a g)⁻¹ = G.Z c ∧
      ∀ v, S.compact (L.τ g v) a =
        ((‖(B.move B.bottom a g).det‖⁻¹ ^ n : ℝ) : ℂ) * S.compact v c := by
  obtain ⟨p,c,he⟩ := u.frame.native.decompose (a.val * g)
  change a.val * g = p.val * c.val at he
  have hj := B.jacobian he
  have hu : IsUnit (B.move B.bottom a g).det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one hj))
  refine ⟨c,?_,?_⟩
  · rw [B.ratio he,mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
  intro v
  rw [inv_eq_of_mul_eq_one_right hj,← hn p,← S.formula v p c,← S.translate]
  change S.compact (L.τ a.val (L.τ g v)) 1 = S.compact (L.τ (p.val * c.val) v) 1
  rw [← he,map_mul]
  rfl

end Model

end BMSZ.Theory.SiegelGraph
